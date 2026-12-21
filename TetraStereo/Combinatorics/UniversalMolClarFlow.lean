module

public import TetraStereo.Combinatorics.UniversalMolClarDual

@[expose] public section

/-! # Local accounting for alternating changes

A circulation crossing a nonconstant height must cross it in both
directions. A set that the circulation cannot cross can be split
off without changing conservation on either side.
-/
namespace TetraStereo.Clar.Dual
open Finset
open scoped Classical
noncomputable section
variable {A F K : Type*} {D : Net A F} {c : A → ℤ} {x : K → F → ℤ}

/-- The individual heights are normalized to zero outside. Changes
have pairwise disjoint edge boundaries. -/
structure Changes (D : Net A F) (c : A → ℤ) (x : K → F → ℤ) : Prop where
  base : ∀ i, x i D.root = 0
  active : ∀ i, ∃ f, x i f ≠ 0
  disjoint : ∀ i j, i ≠ j → ∀ e, x i (D.s e) ≠ x i (D.t e) → x j (D.s e) = x j (D.t e)
  charge : ∀ i e, x i (D.t e) < x i (D.s e) → c e = 1

def Meets (D : Net A F) (m : A → ℕ) (u : F → ℤ) :=
  ∃ e, m e ≠ 0 ∧ u (D.s e) ≠ u (D.t e)

def Closed (D : Net A F) (m : A → ℕ) (S : Finset F) :=
  ∀ e, m e ≠ 0 → (D.s e ∈ S ↔ D.t e ∈ S)

def part (D : Net A F) (m : A → ℕ) (S : Finset F) (e : A) :=
  if D.s e ∈ S then m e else 0

/-- The internal dual increments have constant cost 1/3 modulo a
potential, multiplied by three to keep arithmetic integral. -/
def Calibrated (D : Net A F) (c : A → ℤ) :=
  ∃ u : F → ℤ, ∀ e, D.s e ≠ D.root → D.t e ≠ D.root →
    3 * c e = 1 + drop D u e

variable [Fintype A] {m : A → ℕ} {u : F → ℤ} {S : Finset F}

theorem Meets.positive (h : Meets D m u) (bal : Balanced D m) :
    ∃ e, m e ≠ 0 ∧ u (D.t e) < u (D.s e) := by
  by_contra! no
  have nonpos (e : A) (_ : e ∈ univ) : (m e : ℤ) * drop D u e ≤ 0 := by
    by_cases he : m e = 0
    · simp [he]
    · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (sub_nonpos.mpr (no e he))
  obtain ⟨e,he,ne⟩ := h
  have eq := (sum_eq_zero_iff_of_nonpos nonpos).mp (bal u) e (mem_univ _)
  exact mul_ne_zero (by omega : (m e : ℤ) ≠ 0) (sub_ne_zero.mpr ne) eq

theorem pay (h : Changes D c x) (nonneg : ∀ e, 0 ≤ c e) (bal : Balanced D m)
    (U : Finset K) (hit : ∀ i ∈ U, Meets D m (x i)) :
    (U.card : ℤ) ≤ mass m c := by
  choose w pos dec using fun i : U => (hit i i.property).positive bal
  have inj : Function.Injective w := by
    intro i j he
    by_contra ne
    have e := h.disjoint i j (fun eq => ne (Subtype.ext eq)) (w i) (dec i).ne'
    rw [he] at e
    exact (dec j).ne' e
  calc
    _ = ∑ _i : U, (1 : ℤ) := by simp
    _ ≤ ∑ i : U, (m (w i) : ℤ) * c (w i) := by
      apply sum_le_sum
      intro i _
      rw [h.charge i _ (dec i),mul_one]
      have := pos i
      omega
    _ = ∑ e ∈ univ.image w, (m e : ℤ) * c e := by rw [sum_image inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (nonneg i))

theorem part_closed (cl : Closed D m S) (bal : Balanced D m) :
    Balanced D (part D m S) := by
  intro v
  rw [← bal (fun f => if f ∈ S then v f else 0)]
  apply sum_congr rfl
  intro e _
  by_cases he : m e = 0
  · simp [part,he]
  · simp only [part,drop,cl e he]
    split <;> simp

theorem part_face (D : Net A F) (m : A → ℕ) {f : F} (hf : f ∈ S) :
    mass (part D m S) (atFace D f) = mass m (atFace D f) := by
  apply sum_congr rfl
  intro e _
  by_cases eq : D.s e = f <;> simp [part,atFace,eq,hf]

variable [Fintype F]

omit [Fintype A] in
theorem Closed.compl (h : Closed D m S) : Closed D m Sᶜ :=
  fun e he => by simp only [mem_compl,h e he]

theorem part_add (D : Net A F) (m : A → ℕ) (S : Finset F) (c : A → ℤ) :
    mass (part D m S) c + mass (part D m Sᶜ) c = mass m c := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : D.s e ∈ S <;> simp [part,h]

omit [Fintype F] in
theorem inside_cost (cal : Calibrated D c) (bal : Balanced D m) (cl : Closed D m S)
    (inner : D.root ∉ S) (met : ∀ f ∈ S, 1 ≤ mass m (atFace D f)) :
    (S.card : ℤ) ≤ 3 * mass (part D m S) c := by
  obtain ⟨v,hv⟩ := cal
  let n := part D m S
  have cover (f : F) (hf : f ∈ S) : 1 ≤ mass n (atFace D f) := by
    rw [show n = part D m S from rfl,part_face D m hf]
    exact met f hf
  calc
    _ = ∑ _f ∈ S, (1:ℤ) := by simp
    _ ≤ ∑ f ∈ S, mass n (atFace D f) := sum_le_sum cover
    _ = ∑ e, (n e : ℤ) := by
      simp only [mass]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases he : D.s e ∈ S
      · rw [sum_eq_single_of_mem (D.s e) he]
        · simp [atFace]
        · intro f _ ne
          simp [atFace,Ne.symm ne]
      · simp [n,part,he]
    _ = (∑ e, (n e : ℤ)) + mass n (drop D v) := by rw [part_closed cl bal v,add_zero]
    _ = _ := by
      unfold mass
      rw [← sum_add_distrib,Finset.mul_sum]
      apply sum_congr rfl
      intro e _
      change (n e : ℤ) + (n e : ℤ) * drop D v e = 3 * ((n e : ℤ) * c e)
      by_cases zero : n e = 0
      · simp [zero]
      have se : D.s e ∈ S := by by_contra he; simp [n,part,he] at zero
      have te := (cl e (by simpa [n,part,se] using zero)).mp se
      have eq := hv e (fun eq => inner (eq ▸ se)) (fun eq => inner (eq ▸ te))
      rw [mul_left_comm,eq]
      ring

assert_kernel_only pay
assert_kernel_only inside_cost

end
end TetraStereo.Clar.Dual
