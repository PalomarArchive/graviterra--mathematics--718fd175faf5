module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenHinge

@[expose] public section

/-! # The limiting likelihood ratios occur on every output of the paired masks -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri} {r : Bool} {z : Site → Bool}

theorem Hinge.exact (h : Hinge r F) (a : commonFlag r z = true) :
    (bridge F z).re = gainAt r := by
  have t : (∑ z, (bridge F z).re) = ∑ z, ((commonFlag r z).toNat : ℝ) * gainAt r := by
    rw [←Complex.re_sum,bridge_total h.palette.frame,←sum_mul,←Nat.cast_sum,common_count]
    cases r <;> norm_num [gainAt]
  simpa only [a,Bool.toNat_true,Nat.cast_one,one_mul] using
    (sum_eq_sum_iff_of_le (fun z _ => h.bound z)).mp t z (mem_univ _)

theorem Hinge.label (h : Hinge r F) (z : Site → Bool) :
    law F false z = ratioAt r (commonFlag r z) * law F true z := by
  rw [(levels F z).1,(levels F z).2]
  cases a : commonFlag r z
  · rw [h.off a]
    simp [ratioAt]
    ring
  rw [h.exact a,strength,(h.on a).1,(h.on a).2]
  cases r <;> norm_num [ratioAt,peak,gainAt,linkWeight]

theorem Hinge.alive (h : Hinge r F) (a : commonFlag r z = true) :
    law F true z = if r then 1/48 else 5/96 := by
  rw [(levels F z).2,h.exact a,strength,(h.on a).1,(h.on a).2]
  cases r <;> norm_num [gainAt,linkWeight]

theorem Hinge.mass (h : Hinge r F) :
    ∑ z, (if commonFlag r z then law F true z else 0) = high r true := by
  have d (z) : (if commonFlag r z then law F true z else 0) =
      ((commonFlag r z).toNat : ℝ) * (if r then 1/48 else 5/96) := by
    cases a : commonFlag r z
    · simp
    simp [h.alive a]
  simp only [d,←sum_mul,←Nat.cast_sum,common_count]
  cases r <;> norm_num [high]

def marker (r : Bool) (z : Site → Bool) (v : Bool) : ℝ :=
  if commonFlag r z = v then 1 else 0

theorem Hinge.extract (h : Hinge r F) (v : Bool) :
    flipLaw r true v = ∑ z, law F true z * marker r z v := by
  cases v
  · have e (z) : law F true z * marker r z false =
        law F true z - (if commonFlag r z then law F true z else 0) := by
      unfold marker
      cases commonFlag r z <;> simp
    simp only [e,sum_sub_distrib,h.mass,law_total h.palette.frame]
    rfl
  simpa only [marker,mul_ite,mul_one,mul_zero] using! h.mass.symm

assert_kernel_only Hinge.label
assert_kernel_only Hinge.extract

end
end TetraStereo.Clar.Hidden
