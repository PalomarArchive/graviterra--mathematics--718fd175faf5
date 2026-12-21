module

public import TetraStereo.Combinatorics.UniversalMolClarProductWedge

@[expose] public section

/-! # Signed half-differences are exact product amplitudes

In the stored convention the spinor of an ordinary sample is
((1-t)/2,(1+t)/2). A half-difference in that variable replaces
the spinor by (-1/2,1/2), independently at each listed site.
-/
namespace TetraStereo.Clar.Physical
open Finset MvPolynomial Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} {i : J} {l : List J}

def half (l : List J) (y : J → ℂ) : Row J :=
  fun j b => if j ∈ l then (if b then 1 else -1) / 2 else slot b (y j)

variable [Fintype J]

theorem half_step (hi : i ∉ l) (y : J → ℂ) (x : Spin J) :
    (∏ j, half (i::l) y j (x j)) =
     ((∏ j, half l (Function.update y i 1) j (x j)) -
       (∏ j, half l (Function.update y i (-1)) j (x j))) / 2 := by
  let a := ∏ j ∈ univ.erase i, half l y j (x j)
  have c : (∏ j, half (i::l) y j (x j)) = (if x i then 1 else -1) / 2 * a := by
    rw [←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · exact ite_eq_left (List.mem_cons_self ..)
    apply prod_congr rfl
    intro j hj
    simp [half,(mem_erase.mp hj).1]
  have h (t : ℂ) : (∏ j, half l (Function.update y i t) j (x j)) = slot (x i) t * a := by
    rw [←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp only [half,ite_eq_right hi,Function.update_self]
    apply prod_congr rfl
    intro j hj
    rw [half,Function.update_of_ne (mem_erase.mp hj).1]
    rfl
  rw [c,h,h,slot,slot]
  ring

theorem half_chart [DecidableEq J] (A : Spin J → ℂ) (hl : l.Nodup) (y : J → ℂ) :
    minus l (fun z => eval z (Quantum.chart A)) y =
      ∑ x, A x * ∏ j, half l y j (x j) := by
  induction l generalizing y with
  | nil => simp [minus,chart_eval,half]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [minus,ih hl.2,ih hl.2,←sum_sub_distrib,sum_div]
    exact sum_congr rfl fun x _ => by rw [half_step hl.1]; ring

variable {I : Type*} [Fintype I] {f : Poly (Sites I)}

theorem half_dot (thin : Thin f) (w : Stripe.Event I) :
    dot (half w.neg w.y) (Matching.outcomes f) = minus w.neg (fun z => eval z f) w.y := by
  let A := Matching.outcomes f
  have e : Quantum.chart A = f := chart_onto thin
  have h := half_chart A w.nd w.y
  rw [e] at h
  rw [h,dot]
  exact sum_congr rfl fun _ _ => mul_comm _ _

assert_kernel_only half_chart
assert_kernel_only half_dot
end
end TetraStereo.Clar.Physical
