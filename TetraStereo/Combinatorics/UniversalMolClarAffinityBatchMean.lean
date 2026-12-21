module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchAtom

@[expose] public section

/-! # Resampling a single local output under its trace law -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {r : Plan Site Z}

def linearSlot (w : Site → Mat) (i : Site) : Mat →ₗ[ℝ] ℝ where
  toFun a := D (Function.update w i a)
  map_add' a b := by simpa only [one_smul,one_mul] using D_linear w i a b 1 1
  map_smul' r a := by
    simpa only [zero_smul,add_zero,zero_mul,smul_eq_mul,RingHom.id_apply] using D_linear w i a a r 0

theorem mean_i (f : ∀ j, Frame (F j)) (w : Site → Mat) (i : Site) :
    (∑ x, weight (F i x) * D (Function.update w i (mark (ray i (F i x))))) =
      D (Function.update w i 1) := by
  have h := congrArg (linearSlot w i) (point_sum (f i) i)
  simp only [point_mark,map_sum,map_smul,smul_eq_mul] at h
  exact h

def viewRay (F : Site → Z → Bra) (z : Site → Z) (i : Site) := ray i (F i (z i))

theorem mean_probe (f : ∀ j, Frame (F j)) (z : Site → Z) {i : Site} {T : Mask} (e : i ∉ T) :
    (∑ x, weight (F i x) *
      probe (viewRay F (Function.update z i x)) (insert i T)) =
        probe (viewRay F z) T := by
  let w j := if j ∈ T then mark (viewRay F z j) else 1
  have a (x : Z) : probe (viewRay F (Function.update z i x)) (insert i T) =
      D (Function.update w i (mark (ray i (F i x)))) := by
    apply congrArg D
    funext j
    by_cases p : j = i
    · subst j; simp [viewRay]
    simp [viewRay,p,w]
  have b : Function.update w i 1 = w := by
    rw [←(show w i = 1 by simp [e,w]),Function.update_eq_self]
  simp only [a,mean_i f,b]
  rfl

assert_kernel_only mean_probe

end
end TetraStereo.Clar.Affinity.Batch
