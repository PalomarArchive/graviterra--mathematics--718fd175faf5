module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenOrthogonal
public import TetraStereo.Combinatorics.UniversalMolClarHiddenOverlap

@[expose] public section

/-! # Interference and total variation bounds in one copy -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Z → Bra}

def variation {K : Type*} [Fintype K] (P Q : K → ℝ) : ℝ :=
  ∑ z, |P z - Q z| / ((2 : ℕ) : ℝ)

def table (F : Sites I → Z → Bra) (v : Bits I → ℂ) (z : Sites I → Z) : ℝ :=
  Complex.normSq (observed F v z)

theorem visibility (a b : ℂ) :
    |Complex.normSq (Dimer.d * (a+b)) - Complex.normSq (Dimer.d * (a-b))| / 2 =
      |(conj a * b).re| := by
  have e : Complex.normSq Dimer.d = 1/2 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Dimer.d_real,Dimer.d_sq]
    norm_num
  have k : Complex.normSq (Dimer.d * (a+b)) - Complex.normSq (Dimer.d * (a-b)) =
      2 * (conj a * b).re := by
    rw [Complex.normSq_mul,Complex.normSq_mul,e]
    simp [Complex.normSq_apply]
    ring
  rw [k,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem visibility_le (a b : ℂ) :
    |Complex.normSq (Dimer.d * (a+b)) - Complex.normSq (Dimer.d * (a-b))| / 2 ≤
      ‖a‖ * ‖b‖ := by
  rw [visibility]
  simpa only [norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj a * b)

omit [Fintype J] [Fintype Z] in
theorem Layout.interference (z : Sites I → Z) (b : Bool) :
    observed F (l.cat b) z = Dimer.d *
      (observed F (l.branch false) z + phase b * observed F (l.branch true) z) := by
  simp only [observed,l.cat_apply,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

omit [Fintype J] [Fintype Z] in
theorem Layout.bound (z : Sites I → Z) :
    |table F (l.cat false) z - table F (l.cat true) z| / 2 ≤
      ‖observed F (l.branch false) z‖ * ‖observed F (l.branch true) z‖ := by
  simp only [table,l.interference,phase,Bool.false_eq_true,ite_false,ite_true,
    one_mul,neg_mul,←sub_eq_add_neg]
  exact visibility_le _ _

theorem Layout.variation_bound (f : ∀ i, Frame (F i)) (b : Bool)
    (bal : b = true → ∀ i, Balanced (F i)) :
    variation (table (gauge F) (l.cat false)) (table (gauge F) (l.cat true)) ≤ base b ^ n :=
  (sum_le_sum fun z _ => l.bound z).trans (l.exponential f b bal)

theorem Layout.frames (f : ∀ i, Frame (F i)) :
    variation (table F (l.cat false)) (table F (l.cat true)) ≤ (419/420:ℝ)^n := by
  simpa only [gauge_gauge,base,Bool.false_eq_true,ite_false] using
    l.variation_bound (gauge_frame f) false (by simp)

assert_kernel_only Layout.variation_bound
assert_kernel_only Layout.frames

end
end TetraStereo.Clar.Hidden
