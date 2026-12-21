module

public import TetraStereo.Combinatorics.UniversalMolClarTwinPhysical
public import TetraStereo.Combinatorics.UniversalMolClarPlaneFrame

@[expose] public section

/-! # One common spin axis gives exactly the Z experiment -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def common (U : Plane.Axis) (z : Bits I) : Row (Sites I) := fun i => U (z i)

/-- A single common projective axis, with arbitrary local labels and scalars. -/
def OneAxis (W : Row (Sites I)) :=
  ∃ U : Plane.Axis, Plane.Ortho U ∧ ∃ z : Bits I, ∃ k, W = Product.multiply k (common U z)

omit [Fintype I] in
theorem standard (z : Bits I) : OneAxis (common delta z) := by
  have o : Plane.Ortho delta := by
    intro p q
    cases p <;> cases q <;> simp [Plane.inner,delta]
  exact ⟨delta,o,z,fun _ => 1,by funext i b; simp [Product.multiply]⟩

theorem standard_dot (z : Bits I) (f : Bits I → ℂ) : dot (common delta z) f = f z := by
  rw [dot,sum_eq_single_of_mem z (mem_univ _)]
  · simp [common,delta]
  intro x _ ne
  obtain ⟨i,d⟩ := Function.ne_iff.mp ne
  rw [prod_eq_zero (mem_univ i) (by simp [common,delta,d]),zero_mul]

theorem wedge_axis (U : Plane.Axis) (x y : Bool) :
    Product.wedge (U x) (U y) = Plane.det U * Product.wedge (delta x) (delta y) := by
  cases x <;> cases y <;> simp [delta,Plane.det,Product.wedge] <;> ring

theorem common_bond (U : Plane.Axis) (z : Bits I) (P : Equiv.Perm I) :
    dot (common U z) (Bonds.bond P) =
      Plane.det U ^ Fintype.card I * Bonds.bond P z := by
  have eq := antisymmetric (common delta z) P
  rw [standard_dot] at eq
  rw [antisymmetric,eq]
  simp only [common,wedge_axis U,prod_mul_distrib,prod_const,card_univ]
  ring

theorem synthesis (W : Row (Sites I)) (a : Coeff E) :
    dot W (synthesize a) = ∑ P, a P * dot W (Bonds.bond P.val) := by
  simp only [dot,synthesize,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem common_dot (U : Plane.Axis) (z : Bits I) (a : Coeff E) :
    dot (common U z) (synthesize a) = Plane.det U ^ Fintype.card I * synthesize a z := by
  rw [synthesis]
  simp only [common_bond,synthesize,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem axis_read (a : Drawn E A) (U : Plane.Axis) (z : Bits I) (k : Sites I → ℂ) :
    Quantum.read A (effect (Product.multiply k (common U z))) =
      (Complex.normSq ((∏ i, k i) * Plane.det U ^ Fintype.card I) : ℂ) * gram A z z := by
  obtain ⟨f,h⟩ := a
  rw [read_effect,row_mass,←Complex.ofReal_mul,mul_sum]
  apply congrArg Complex.ofReal
  apply sum_congr rfl
  intro j _
  rw [Product.scaled,←h,common_dot,←mul_assoc,map_mul _ (_ * _),h]
  rfl

theorem same_axis (a : Drawn E A) (b : Drawn E B) :
    (∀ W, OneAxis W → Quantum.read A (effect W) = Quantum.read B (effect W)) ↔
      SameZ A B := by
  constructor
  · intro h z
    have k := h _ (standard z)
    rw [read_effect,read_effect] at k
    rw [row_mass,row_mass]
    simpa only [standard_dot,Quantum.ket] using k
  intro h W ax
  obtain ⟨U,_,z,k,rfl⟩ := ax
  rw [axis_read a,axis_read b,h z]

assert_kernel_only common_bond
assert_kernel_only axis_read
assert_kernel_only same_axis
end
end TetraStereo.Clar.Twin
