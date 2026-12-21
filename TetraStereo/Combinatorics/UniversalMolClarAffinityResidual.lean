module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTrio

@[expose] public section

/-! # Second moments for three independent groups -/
namespace TetraStereo.Clar.Affinity.Cyclic
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {A : Type*} [Fintype A]

def joinedScore (a b c : A → ℝ) (u v w : A → A → ℝ) (x y z : A) :=
  a x + b y + c z + u x y + v y z + w z x

theorem trio_square {p q r : A → ℝ} (ep : ∑ x, p x = 1)
    (eq : ∑ x, q x = 1) (er : ∑ x, r x = 1)
    (a b c : A → ℝ) {u v w : A → A → ℝ}
    (h : Residual p q u) (k : Residual q r v) (s : Residual r p w) :
    trio p q r (fun x y z => joinedScore a b c u v w x y z ^ 2) =
      ex p (fun x => a x ^ 2) + ex q (fun x => b x ^ 2) + ex r (fun x => c x ^ 2) +
      2*(ex p a * ex q b + ex q b * ex r c + ex r c * ex p a) +
      duo p q (fun x y => u x y ^ 2) + duo q r (fun y z => v y z ^ 2) +
      duo r p (fun z x => w z x ^ 2) := by
  have d (x y z : A) : joinedScore a b c u v w x y z ^ 2 =
      piece a b c u v x y z + piece b c a v w y z x + piece c a b w u z x y := by
    unfold joinedScore piece
    ring
  have t := trio_rotate p q r (fun x y z => piece b c a v w y z x)
  have l := trio_rotate r p q (piece c a b w u)
  simp only [d,trio_add,t,←l,orthogonal eq er a b c h k,orthogonal er ep b c a k s,
    orthogonal ep eq c a b s h]
  ring

assert_kernel_only trio_square

end
end TetraStereo.Clar.Affinity.Cyclic
