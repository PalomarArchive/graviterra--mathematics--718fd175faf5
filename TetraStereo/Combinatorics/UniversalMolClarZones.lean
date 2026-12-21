module

public import TetraStereo.Combinatorics.UniversalMolClarFlow

@[expose] public section

/-! # Charging nested changes without an assumption on their order

Choose the first nonzero height of a missed change encountered from
the exterior. Remove that level component, together with the changes
touching it. Each uncharged change left over still has all its nonzero
levels covered. Only the local area estimate depends on the lattice.
-/
namespace TetraStereo.Clar.Dual
open Finset
open scoped Classical
noncomputable section
variable {A F K : Type*} {D : Net A F} {c : A → ℤ} {x : K → F → ℤ}

def Escape (D : Net A F) :=
  ∀ p : F → Prop, ¬p D.root → (∃ f, p f) → ∃ e, p (D.s e) ∧ ¬p (D.t e)

def Stable (D : Net A F) (u : F → ℤ) (S : Finset F) :=
  ∀ e, u (D.s e) = u (D.t e) → (D.s e ∈ S ↔ D.t e ∈ S)

def Touch (D : Net A F) (u : F → ℤ) (S : Finset F) :=
  ∃ e, (D.s e ∈ S ∨ D.t e ∈ S) ∧ u (D.s e) ≠ u (D.t e)

def Area (D : Net A F) (x : K → F → ℤ) :=
  ∀ (i : K) (S : Finset F), D.root ∉ S → Stable D (x i) S →
    ∀ J : Finset K, J.Nonempty → i ∉ J → (∀ j ∈ J, Touch D (x j) S) →
      3 * (J.card + 1) ≤ S.card

variable [Fintype F]

def zone (D : Net A F) (u : F → ℤ) (g : F) :=
  univ.filter fun f => ∀ p : F → Prop, p g →
    (∀ e, u (D.s e) = u (D.t e) → (p (D.s e) ↔ p (D.t e))) → p f

variable {g : F} {u : F → ℤ}

theorem center (D : Net A F) (u : F → ℤ) (g : F) : g ∈ zone D u g :=
  mem_filter.mpr ⟨mem_univ _, fun _ hg _ => hg⟩

theorem stable (D : Net A F) (u : F → ℤ) (g : F) : Stable D u (zone D u g) := by
  intro e he
  simp only [zone,mem_filter,mem_univ,true_and]
  exact ⟨fun h p hp step => (step e he).mp (h p hp step),
    fun h p hp step => (step e he).mpr (h p hp step)⟩

theorem level {f : F} (h : f ∈ zone D u g) : u f = u g :=
  (mem_filter.mp h).2 (fun a => u a = u g) rfl (by intro e he; simp only [he])

theorem const_of_miss {f : F} (h : f ∈ zone D u g) (v : F → ℤ)
    (miss : ¬ Touch D v (zone D u g)) : v f = v g := by
  have r := (mem_filter.mp h).2 (fun a => a ∈ zone D u g ∧ v a = v g)
    ⟨center D u g,rfl⟩
  suffices k : ∀ e, u (D.s e) = u (D.t e) →
      (D.s e ∈ zone D u g ∧ v (D.s e) = v g ↔ D.t e ∈ zone D u g ∧ v (D.t e) = v g) from
    (r k).2
  intro e he
  have eq := stable D u g e he
  by_cases a : D.s e ∈ zone D u g
  · have b : v (D.s e) = v (D.t e) := by_contra fun ne => miss ⟨e,.inl a,ne⟩
    rw [eq,b]
  · simp [a,mt eq.mpr a]

variable {m : A → ℕ} {U : Finset K}

omit [Fintype F] in
theorem first_zone (h : Changes D c x) (esc : Escape D)
    (miss : ¬ ∀ j ∈ U, Meets D m (x j)) :
    ∃ i ∈ U, ∃ g, ¬ Meets D m (x i) ∧ x i g ≠ 0 ∧
      ∀ j ∈ U, j ≠ i → ¬ Meets D m (x j) → x j g = 0 := by
  let marked (f : F) := ∃ i ∈ U, ¬ Meets D m (x i) ∧ x i f ≠ 0
  have start : ¬marked D.root := by
    rintro ⟨i,_,_,ne⟩
    exact ne (h.base i)
  have finish : ∃ f, marked f := by
    push Not at miss
    obtain ⟨i,hi,no⟩ := miss
    obtain ⟨f,hf⟩ := h.active i
    exact ⟨f,i,hi,no,hf⟩
  obtain ⟨e,⟨i,hi,no,ne⟩,clean⟩ := esc marked start finish
  have z (j) (hj : j ∈ U) (hm : ¬Meets D m (x j)) : x j (D.t e) = 0 :=
    by_contra fun nz => clean ⟨j,hj,hm,nz⟩
  refine ⟨i,hi,D.s e,no,ne,?_⟩
  intro j hj je jm
  have step : x i (D.s e) ≠ x i (D.t e) := by rwa [z i hi no]
  exact (h.disjoint i j je.symm e step).trans (z j hj jm)

variable [Fintype A]

def Remaining (D : Net A F) (x : K → F → ℤ) (U : Finset K) (m : A → ℕ) :=
  ∀ i ∈ U, ¬ Meets D m (x i) → ∀ f, x i f ≠ 0 → 1 ≤ mass m (atFace D f)

omit [Fintype A] in
theorem trim {S : Finset F} {j : K} (miss : ¬ Touch D (x j) S)
    (no : ¬ Meets D (part D m Sᶜ) (x j)) : ¬ Meets D m (x j) := by
  rintro ⟨e,he,ne⟩
  have out : D.s e ∉ S := fun a => miss ⟨e,.inl a,ne⟩
  exact no ⟨e,by simp [part,out,he],ne⟩

theorem account (h : Changes D c x) (nonneg : ∀ e, 0 ≤ c e)
    (esc : Escape D) (cal : Calibrated D c) (area : Area D x)
    (U : Finset K) (bal : Balanced D m) (left : Remaining D x U m) :
    (U.card : ℤ) ≤ mass m c := by
  induction U using Finset.strongInductionOn generalizing m with
  | _ U ih =>
    by_cases done : ∀ j ∈ U, Meets D m (x j)
    · exact pay h nonneg bal U done
    obtain ⟨i,hi,g,no,nz,unique⟩ := first_zone h esc done
    let S := zone D (x i) g
    have cl : Closed D m S :=
      fun e he => stable D (x i) g e (by_contra fun ne => no ⟨e,he,ne⟩)
    have inner : D.root ∉ S := fun hr => nz ((level hr).symm.trans (h.base i))
    have inside : (S.card : ℤ) ≤ 3 * mass (part D m S) c :=
      inside_cost cal bal cl inner fun f hf => left i hi no f ((level hf).trans_ne nz)
    let J := (U.erase i).filter fun j => Touch D (x j) S
    let V := (U.erase i).filter fun j => ¬ Touch D (x j) S
    have split : J.card + V.card = (U.erase i).card := card_filter_add_card_filter_not ..
    have er := card_erase_add_one hi
    have paid : (J.card : ℤ) + 1 ≤ mass (part D m S) c := by
      by_cases e : J.Nonempty
      · have := area i S inner (stable D _ _) J e
          (fun he => (mem_erase.mp (mem_filter.mp he).1).1 rfl) (fun _ hj => (mem_filter.mp hj).2)
        omega
      · have z : J.card = 0 := by simp [not_nonempty_iff_eq_empty.mp e]
        have p : 0 < S.card := card_pos.mpr ⟨g,center D _ _⟩
        omega
    have sub : V ⊂ U :=
      ⟨fun j hj => (mem_erase.mp (mem_filter.mp hj).1).2,
       fun e => (mem_erase.mp (mem_filter.mp (e hi)).1).1 rfl⟩
    have small : Remaining D x V (part D m Sᶜ) := by
      intro j hj notMet f nf
      obtain ⟨mem,miss⟩ := mem_filter.mp hj
      obtain ⟨ne,hj'⟩ := mem_erase.mp mem
      have orig := trim miss notMet
      have out : f ∈ Sᶜ := mem_compl.mpr fun hf =>
        nf ((const_of_miss hf _ miss).trans (unique j hj' ne orig))
      rw [part_face D m out]
      exact left j hj' orig f nf
    have rest := ih V sub (part_closed cl.compl bal) small
    rw [← part_add D m S c]
    omega

theorem packing_le_cost [Fintype K] (h : Changes D c x) (nonneg : ∀ e, 0 ≤ c e)
    (esc : Escape D) (cal : Calibrated D c) (area : Area D x)
    (bal : Balanced D m) (met : Covers D m) :
    (Fintype.card K : ℤ) ≤ mass m c :=
  account h nonneg esc cal area univ bal
    (fun i _ _ f hf => met f (fun eq => hf (eq.symm ▸ h.base i)))

assert_kernel_only first_zone
assert_kernel_only account
assert_kernel_only packing_le_cost
end
end TetraStereo.Clar.Dual
