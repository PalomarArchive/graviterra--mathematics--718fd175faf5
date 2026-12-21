module

public import TetraStereo.Combinatorics.UniversalMolClarRanksProducts

@[expose] public section

/-! # A qubit restriction for arbitrary local dimensions

Compare arbitrary product observables with the specified exact
skew supports. All qubit restrictions determine every density entry.
Conversely a fixed two-level embedding transports a qubit example
without introducing any detectable product outside its supports.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {G : J → Type*} [∀ j, Fintype (G j)]
  {i n r s : ℕ} {F : Finset J → Prop}

def Agrees (F : Finset J → Prop) (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n) :=
  ∀ (S : Finset J), F S → ∀ (M : ∀ j, Obs (G j)), (∀ j, Local (j ∈ S) (M j)) →
    read A (product M) = read B (product M)

def LevelTests (G : J → Type*) [∀ j, Fintype (G j)] (F : Finset J → Prop)
    (P : ∀ {i}, Ens (∀ j, G j) i → Prop) :=
  ∀ {i n : ℕ} (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n),
    read A eye = 1 → read B eye = 1 → P A → Agrees F A B → gram A = gram B

theorem Agrees.rows {A : Ens (∀ j, G j) i} {B : Ens (∀ j, G j) n} (h : Agrees F A B)
    (f : ∀ j, Bool → G j) (w : Word J) (keep : F (yset w)) :
    table (encode (product (extract f)) A) w = table (encode (product (extract f)) B) w := by
  apply Complex.ofReal_injective
  rw [moments,moments,compress,compress]
  have eq : matrix w = product (fun j => pauli (w j)) := rfl
  rw [eq,product_pull]
  apply h _ keep
  intro j
  rw [show j ∈ yset w ↔ w j = Y by simp [yset]]
  exact (local_pauli _).pull (extract_real f j)

theorem levels_upper {A : Ens (∀ j, G j) i} {B : Ens (∀ j, G j) n} (lim : Budget A r s)
    (cover : ∀ S, S.card ≤ width (Fintype.card J) r s → F S)
    (h : Agrees F A B) : gram A = gram B := by
  funext x y
  let f (j : J) (b : Bool) : G j := if b then y j else x j
  have b := lim.encoded (product_real (extract_real f))
  have eq := y_upper ((table_limits _).mpr b)
    (ensemble_rank (encode (product (extract f)) B))
    (fun w le => h.rows f w (cover _ le))
  have e := congrFun (congrFun (tomography.mp eq) (fun _ => false)) (fun _ => true)
  simp only [gram,extract_row,f,Bool.false_eq_true,ite_false,ite_true] at e
  exact e

theorem include_agrees (f : ∀ j, Bool → G j) {A : Ens (Spin J) i} {B : Ens (Spin J) n}
    (h : ∀ w, F (yset w) → table A w = table B w) :
    Agrees F (encode (product (includePair f)) A) (encode (product (includePair f)) B) := by
  intro S keep M m
  rw [compress,compress,product_pull]
  apply Span.equal (tens_span (fun j => pull (includePair f j) (M j))
    (P := fun j O => ∃ a, (a = Y ↔ j ∈ S) ∧ O = pauli a)
    (fun j => local_span _ _ ((m j).pull (include_real f j))))
  rintro _ ⟨N,hN,rfl⟩
  choose w hw using hN
  have sub : yset w = S := by
    ext j
    rw [yset,mem_filter,and_iff_right (mem_univ _)]
    exact (hw j).1
  have e : N = pauli ∘ w := funext fun j => (hw j).2
  rw [e]
  exact (moments A w).symm.trans ((congrArg Complex.ofReal (h w (sub.symm ▸ keep))).trans
    (moments B w))

theorem include_mass (f : ∀ j, Bool → G j) (inj : ∀ j, Function.Injective (f j))
    (A : Ens (Spin J) i) :
    read (encode (product (includePair f)) A) eye = read A eye := by
  rw [compress,(include_ortho f inj).2,read,pair_scaled,one_mul]
  rfl

theorem level_restrict [∀ j, Nontrivial (G j)] {P : ∀ {i}, Ens (∀ j, G j) i → Prop}
    {Q : ∀ {i}, Ens (Spin J) i → Prop} (h : LevelTests G F P)
    (embed : ∀ {i} (A : Ens (Spin J) i) (f : ∀ j, Bool → G j),
      Q A → P (encode (product (includePair f)) A)) :
    Logical (fun w => F (yset w)) Q := by
  choose a b n using fun j => exists_pair_ne (G j)
  let f (j : J) (v : Bool) : G j := if v then b j else a j
  have inj (j : J) : Function.Injective (f j) := by
    intro v w
    cases v <;> cases w <;> simp [f,n j,(n j).symm]
  intro i m A B u v lim e
  exact (faithful (include_ortho f inj) A B).mp (h _ _ ((include_mass f inj A).trans u)
    ((include_mass f inj B).trans v) (embed A f lim) (include_agrees f e))

assert_kernel_only levels_upper
assert_kernel_only include_agrees
assert_kernel_only level_restrict
end
end TetraStereo.Clar.Quantum.Ranks
