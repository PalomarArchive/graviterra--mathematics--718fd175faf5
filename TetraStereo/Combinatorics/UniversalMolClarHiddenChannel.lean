module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSigns

@[expose] public section

/-! # A state-independent simulation channel for common-contrast experiments -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {K L : Type*} [Fintype K] [Fintype L] {P Q : K → ℝ} {U V : L → ℝ} {r h g : ℝ}

/-- The uninformative part of a target output law, normalized to total mass one. -/
def remainder (r g a b : ℝ) : ℝ := (r*(a+b) - |a-b|) / (2*(r-g))

/-- A fresh coin conditional on the sign of the source likelihood difference d.
Here h and g are the total variations of the source and target. -/
def channel (r h g d a b : ℝ) : ℝ :=
  remainder r g a b +
    active d * (|a-b|/(2*h) - (g/h) * remainder r g a b) +
    polarity d * ((a-b)/(2*h))

private theorem channel_nn {a b : ℝ} (d : ℝ) (pos : 0 < h) (e : g ≤ h)
    (u : h < r) (pa : 0 ≤ a) (pb : 0 ≤ b) (t : a=b ∨ |a-b|=r*(a+b)) :
    0 ≤ channel r h g d a b := by
  have l := lt_of_le_of_lt e u
  have f : 0 ≤ remainder r g a b := by
    apply div_nonneg _ (by have j := sub_pos.mpr l; positivity)
    rcases t with t|t
    · rw [show a-b=0 from sub_eq_zero.mpr t,abs_zero,sub_zero]
      exact mul_nonneg (pos.trans u).le (add_nonneg pa pb)
    rw [t,sub_self]
  have k := mul_nonneg (sub_nonneg.mpr ((div_le_one pos).mpr e)) f
  unfold channel active polarity
  by_cases s : d = 0
  · simpa [s] using f
  rw [ite_eq_right s,ite_eq_right s]
  have m : |(a-b)/(2*h)| = |a-b|/(2*h) := by rw [abs_div,abs_of_pos (by positivity : 0 < 2*h)]
  split
  · linarith only [k,m,le_abs_self ((a-b)/(2*h))]
  linarith only [k,m,neg_le_abs ((a-b)/(2*h))]

theorem remainder_mass (t : g = variation P Q) (u : g < r)
    (p : Distribution P) (q : Distribution Q) :
    (∑ z, remainder r g (P z) (Q z)) = 1 := by
  simp only [remainder,←sum_div,sum_sub_distrib,←mul_sum,sum_add_distrib,
    difference_total,p.2,q.2,←t]
  rw [div_eq_iff (show (2:ℝ)*(r-g) ≠ 0 by have v := sub_pos.mpr u; positivity)]
  ring

theorem channel_distribution (d : ℝ) (pos : 0 < h) (e : g ≤ h) (u : h < r)
    (t : g = variation P Q) (p : Distribution P) (q : Distribution Q) (c : Contrast r P Q) :
    Distribution (fun z => channel r h g d (P z) (Q z)) := by
  refine ⟨fun z => channel_nn d pos e u (p.1 z) (q.1 z) (c z),?_⟩
  simp only [channel,sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_div,
    remainder_mass t (lt_of_le_of_lt e u) p q,difference_total,p.2,q.2,←t]
  ring

theorem channel_total {T : K → ℝ} {d : K → ℝ} {s : ℝ} (t : Distribution T)
    (a : ∑ z, T z * active (d z) = h/r)
    (b : ∑ z, T z * polarity (d z) = s) (u v : ℝ) :
    (∑ z, T z * channel r h g (d z) u v) =
      (1 - (h/r)*(g/h)) * remainder r g u v + h/r*(|u-v|/(2*h)) + s*((u-v)/(2*h)) := by
  simp only [channel,mul_add,←mul_assoc,sum_add_distrib,←sum_mul,t.2,a,b]
  ring

assert_kernel_only channel_distribution
assert_kernel_only channel_total

end
end TetraStereo.Clar.Hidden
