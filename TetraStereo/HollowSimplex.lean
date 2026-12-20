module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! Lebesgue volume of an arbitrary coordinate simplex by successive slicing. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
open scoped ENNReal

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def gauge (L x : Vec n) : ℝ := ∑ i, x i / L i

def region (L : Vec n) (b : ℝ) : Set (Vec n) :=
  {x | (∀ i, 0 ≤ x i) ∧ gauge L x ≤ b}

theorem continuous_gauge (L : Vec n) : Continuous (gauge L) := by
  unfold gauge
  fun_prop

theorem closed_region (L : Vec n) (b : ℝ) : IsClosed (region L b) := by
  change IsClosed ({x : Vec n | ∀ i, 0 ≤ x i} ∩ {x | gauge L x ≤ b})
  refine IsClosed.inter ?_ (isClosed_le (continuous_gauge L) continuous_const)
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

theorem convex_region (L : Vec n) (b : ℝ) : Convex ℝ (region L b) := by
  intro x hx y hy a c ha hc hac
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i))
  have eq : gauge L (a • x + c • y) = a * gauge L x + c * gauge L y := by
    simp only [gauge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
      mul_div_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eq]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hc, congrArg (fun z => z * b) hac]

def split (n : ℕ) : (ℝ × Vec n) ≃ᵐ Vec (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem split_zero (t : ℝ) (x : Vec n) : split n (t,x) 0 = t := by
  simp [split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem split_succ (t : ℝ) (x : Vec n) (i : Fin n) :
    split n (t,x) i.succ = x i := by
  simp [split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem split_preserves (n : ℕ) : MeasurePreserving (split n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

def rest (L : Vec (n+1)) : Vec n := fun i => L i.succ

theorem slice_iff {L : Vec (n+1)} (hL : ∀ i, 0 < L i) (b t : ℝ) (x : Vec n) :
    split n (t,x) ∈ region L b ↔ t ∈ Icc 0 (b * L 0) ∧ x ∈ region (rest L) (b - t / L 0) := by
  have e : gauge L (split n (t,x)) = t / L 0 + gauge (rest L) x := by
    unfold gauge rest
    rw [Fin.sum_univ_succ]
    simp only [split_zero, split_succ]
  change ((∀ i, 0 ≤ split n (t,x) i) ∧ gauge L (split n (t,x)) ≤ b) ↔ _
  rw [Fin.forall_fin_succ, e]
  simp only [split_zero, split_succ]
  constructor
  · rintro ⟨⟨ht,hx⟩,hs⟩
    have nn : 0 ≤ gauge (rest L) x := Finset.sum_nonneg fun i _ =>
      div_nonneg (hx i) (hL i.succ).le
    exact ⟨⟨ht,(div_le_iff₀ (hL 0)).mp (by linarith)⟩,hx,by linarith⟩
  · rintro ⟨⟨ht,_⟩,hx,hs⟩
    exact ⟨⟨ht,hx⟩,by linarith⟩

theorem cone_integral (n : ℕ) {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (k : ℝ) :
    (∫ t in Icc 0 (b * l), (b - t / l) ^ n * k) =
      l * (b^(n+1) / (n+1)) * k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (mul_nonneg hb hl.le),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_div (fun x : ℝ => x ^ n) hl.ne' b]
  rw [mul_div_cancel_right₀ _ hl.ne', sub_self, zero_div, sub_zero, integral_pow]
  simp

theorem volume_region (L : Vec n) (hL : ∀ i, 0 < L i) (b : ℝ) (hb : 0 ≤ b) :
    volume (region L b) = ENNReal.ofReal (b ^ n * ((∏ i, L i) / n.factorial)) := by
  induction n generalizing b with
  | zero =>
    have h : region L b = univ := by
      ext x
      simp [region, gauge, hb]
    rw [h]
    simp [Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) (0 : Vec 0)]
  | succ n ih =>
    let J := Icc 0 (b * L 0)
    let K := (∏ i, rest L i) / (n.factorial : ℝ)
    let g := fun t : ℝ => (b - t / L 0)^n * K
    have hrest : ∀ i, 0 < rest L i := fun i => hL i.succ
    have hg : Continuous g := by unfold g; fun_prop
    have hpos : ∀ t ∈ J, 0 ≤ g t := by
      intro t ht
      have p : 0 ≤ b - t / L 0 := sub_nonneg.mpr ((div_le_iff₀ (hL 0)).mpr ht.2)
      have pk : 0 ≤ K := div_nonneg (Finset.prod_nonneg fun i _ => (hrest i).le) (by positivity)
      exact mul_nonneg (pow_nonneg p _) pk
    have hmeas : MeasurableSet J := measurableSet_Icc
    have hin : Integrable (J.indicator g) volume :=
      (hg.integrableOn_Icc).integrable_indicator hmeas
    have hn : 0 ≤ᵐ[volume] J.indicator g :=
      Filter.Eventually.of_forall fun t => by
        change 0 ≤ J.indicator g t
        by_cases ht : t ∈ J
        · rw [indicator_of_mem ht]; exact hpos t ht
        · rw [indicator_of_notMem ht]
    have hp : MeasurableSet (split n ⁻¹' region L b) :=
      (split n).measurable (closed_region L b).measurableSet
    rw [← (split_preserves n).measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_apply hp]
    calc
      _ = ∫⁻ t, ENNReal.ofReal (J.indicator g t) := by
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ J
        · have e : Prod.mk t ⁻¹' (split n ⁻¹' region L b) = region (rest L) (b - t / L 0) := by
            ext x
            exact (slice_iff hL b t x).trans (and_iff_right ht)
          rw [e, ih (rest L) hrest _ (sub_nonneg.mpr ((div_le_iff₀ (hL 0)).mpr ht.2)),
            indicator_of_mem ht]
        · have e : Prod.mk t ⁻¹' (split n ⁻¹' region L b) = ∅ := by
            ext x
            exact (slice_iff hL b t x).trans (by simp [show t ∉ Icc 0 (b * L 0) from ht])
          rw [e,measure_empty,indicator_of_notMem ht,ENNReal.ofReal_zero]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hin hn, integral_indicator hmeas]
        unfold J g
        rw [cone_integral n hb (hL 0),Fin.prod_univ_succ,Nat.factorial_succ]
        push_cast
        unfold K rest
        congr 1
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.convex_region
assert_kernel_only Hollow.Simplex.slice_iff
assert_kernel_only Hollow.Simplex.volume_region
#print axioms Hollow.Simplex.volume_region
