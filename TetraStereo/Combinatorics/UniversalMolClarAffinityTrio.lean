module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityPath

@[expose] public section

/-! # Three independent edge outcomes and centered cross terms -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {A : Type*} [Fintype A]

def trio (p q r : A → ℝ) (g : A → A → A → ℝ) :=
  ex p fun x => ex q fun y => ex r (g x y)

def Residual (p q : A → ℝ) (u : A → A → ℝ) : Prop :=
  (∀ x, ex q (u x) = 0) ∧ ∀ y, ex p (fun x => u x y) = 0

theorem trio_rotate (p q r : A → ℝ) (g : A → A → A → ℝ) :
    trio p q r g = trio q r p (fun y z x => g x y z) := by
  show duo p q (fun x y => ex r (g x y)) = _
  rw [duo_comm]
  exact congrArg (ex q) (funext fun y => duo_comm p r (fun x z => g x y z))

theorem trio_add (p q r : A → ℝ) (g h : A → A → A → ℝ) :
    trio p q r (fun x y z => g x y z + h x y z) = trio p q r g + trio p q r h := by
  simp only [trio,ex_add]

def piece (a b c : A → ℝ) (u v : A → A → ℝ) (x y z : A) :=
  a x ^ 2 + u x y ^ 2 + 2*(a x * b y + a x * u x y + b y * u x y +
    c z * u x y + u x y * v y z)

theorem orthogonal {p q r : A → ℝ} (eq : ∑ x, q x = 1) (er : ∑ x, r x = 1)
    (a b c : A → ℝ) {u v : A → A → ℝ} (h : Residual p q u) (k : Residual q r v) :
    trio p q r (piece a b c u v) =
      ex p (fun x => a x ^ 2) + duo p q (fun x y => u x y ^ 2) +
        2 * (ex p a * ex q b) := by
  have s : duo p q (fun x y => b y * u x y) = 0 := by
    rw [duo_comm]
    simp only [duo,ex_left,h.2,mul_zero,ex_const eq]
  unfold duo at s
  unfold piece
  simp only [trio,duo,ex_add,ex_left,ex_right,ex_const eq,ex_const er,k.1,h.1,mul_zero,
    add_zero,s]

assert_kernel_only orthogonal

end
end TetraStereo.Clar.Affinity.Cyclic
