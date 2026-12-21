module

public import TetraStereo.Combinatorics.UniversalMolClarSupportAxes

@[expose] public section

/-! # Support tests for arbitrary mixtures

A total singlet ensemble has every column in the singlet subspace.
Invariance of the density matrix under conjugation by rotations alone
would be weaker. Equalities use the actual diagonal Gram entries,
so a zero forces the same outcome to vanish in every ensemble member.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {H : Type*} {r s : ℕ}

/-- An outcome predicate has probability one for normalized ensembles. -/
def Only (P : H → Prop) (A : Ens H r) :=
  ∀ x, gram A x x ≠ 0 → P x

theorem row_mass (A : Ens H r) (x : H) :
    gram A x x = ((∑ j, Complex.normSq (A x j) : ℝ) : ℂ) := by
  simp only [gram,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem row_zero (A : Ens H r) (x : H) :
    gram A x x = 0 ↔ ∀ j, A x j = 0 := by
  rw [row_mass,Complex.ofReal_eq_zero]
  have h := sum_eq_zero_iff_of_nonneg
    (s := (univ : Finset (Fin r))) (fun j _ => Complex.normSq_nonneg (A x j))
  simp only [h,mem_univ,forall_true_left,Complex.normSq_eq_zero]

theorem only_iff {P : H → Prop} {A : Ens H r} :
    Only P A ↔ ∀ j x, ket A j x ≠ 0 → P x := by
  constructor
  · exact fun h j x n => h x (fun e => n ((row_zero A x).mp e j))
  · intro h x n
    by_contra t
    exact n ((row_zero A x).mpr fun j => by
      by_contra e
      exact t (h j x e))

theorem Only.transport {P : H → Prop} {A : Ens H r} {B : Ens H s}
    (h : Only P A) (e : SameZ A B) : Only P B :=
  fun x n => h x (by rwa [e])

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → V → Prop}
  {A : Ens (Spin V) r} {B : Ens (Spin V) s} {f g : Spin V → ℂ}

/-- The full physical matching span, enforced separately on every column. -/
def InSpan (E : V → V → Prop) (A : Ens (Spin V) r) :=
  ∀ j, ket A j ∈ span E univ

/-- Every subnormalized vector is fixed under all common SU(2) rotations. -/
def TotalSinglet (A : Ens (Spin V) r) :=
  ∀ U : Obs Bool, det U = 1 → Ortho U 1 → encode (power V U) A = A

def xSetting (A : Ens (Spin V) r) := encode (power V xGate) A

def SameX (A : Ens (Spin V) r) (B : Ens (Spin V) s) :=
  SameZ (xSetting A) (xSetting B)

theorem total_iff : TotalSinglet A ↔ ∀ j, Invariant (ket A j) := by
  constructor
  · intro h j U d o
    exact funext fun x => congrFun (congrFun (h U d o) x) j
  · intro h U d o
    exact funext fun x => funext fun j => congrFun (h j U d o) x

theorem singles_iff (d : TwoDegenerate E) :
    InSpan E A ↔ TotalSinglet A ∧ Only (Admissible E univ) A := by
  simp only [InSpan,singlet_support d,forall_and,total_iff,only_iff,Supported]

theorem common_iff (d : TwoDegenerate E) :
    InSpan E A ↔ Only (Admissible E univ) A ∧
      Only (fun x : Spin V => magnet x = 0) (xSetting A) := by
  simp only [InSpan,support_test d,forall_and,only_iff,Supported,Xcheck]
  rfl

theorem InSpan.singlet (h : InSpan E A) : TotalSinglet A :=
  total_iff.mpr fun j => member_invariant (h j)

theorem InSpan.words (h : InSpan E A) : Only (Admissible E univ) A :=
  only_iff.mpr fun j => member_support (h j)

theorem InSpan.x_words (h : InSpan E A) :
    Only (fun x : Spin V => magnet x = 0) (xSetting A) :=
  only_iff.mpr fun j => collective_iff.mp (member_zero (h j))

theorem InSpan.confine (h : InSpan E A) (d : TwoDegenerate E)
    (t : TotalSinglet B) (e : SameZ A B) : InSpan E B :=
  (singles_iff d).mpr ⟨t,h.words.transport e⟩

theorem InSpan.confine_x (h : InSpan E A) (d : TwoDegenerate E)
    (z : SameZ A B) (x : SameX A B) : InSpan E B :=
  (common_iff d).mpr ⟨h.words.transport z,h.x_words.transport x⟩

theorem inSpan_vector : InSpan E (vector f) ↔ f ∈ span E univ :=
  ⟨fun h => h 0,fun h _ => h⟩

theorem total_vector : TotalSinglet (vector f) ↔ Invariant f := by
  rw [total_iff]
  exact ⟨fun h => h 0,fun h _ => h⟩

omit [Fintype V] [DecidableEq V] in
theorem labelled_z : SameZ (vector f) (vector g) ↔
    ∀ x, Complex.normSq (f x) = Complex.normSq (g x) := by
  simp only [SameZ,row_mass,vector,Complex.ofReal_inj,Fintype.sum_unique]

theorem labelled_x : SameX (vector f) (vector g) ↔
    ∀ x, Complex.normSq (inX f x) = Complex.normSq (inX g x) :=
  labelled_z (f := inX f) (g := inX g)

theorem confine_pure (d : TwoDegenerate E) (h : f ∈ span E univ)
    (t : Invariant g) (z : ∀ x, Complex.normSq (f x) = Complex.normSq (g x)) :
    g ∈ span E univ :=
  inSpan_vector.mp ((inSpan_vector.mpr h).confine d (total_vector.mpr t) (labelled_z.mpr z))

theorem confine_pure_x (d : TwoDegenerate E) (h : f ∈ span E univ)
    (z : ∀ x, Complex.normSq (f x) = Complex.normSq (g x))
    (x : ∀ y, Complex.normSq (inX f y) = Complex.normSq (inX g y)) :
    g ∈ span E univ :=
  inSpan_vector.mp ((inSpan_vector.mpr h).confine_x d (labelled_z.mpr z) (labelled_x.mpr x))

assert_kernel_only row_zero
assert_kernel_only singles_iff
assert_kernel_only common_iff
assert_kernel_only InSpan.confine
assert_kernel_only InSpan.confine_x
assert_kernel_only confine_pure
assert_kernel_only confine_pure_x
end
end TetraStereo.Clar.Support
