module

public import TetraStereo.Engine.RingRotorSplitSwitchCut

@[expose] public section

/-! # A lower cutoff in the conditional transform -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

variable [IsProbabilityMeasure μ]

theorem Process.discount_bound (P : Process μ ℱ B) (d k : ℝ) :
    ∀ᵐ ω ∂μ, ‖discount B k d ω‖ ≤ 1 := by
  filter_upwards [P.path] with ω hp
  have ht : 0 ≤ time B d ω := hp.hit_nonneg d
  rw [discount, Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem Process.cut_law (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hk : 0 < k)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Icc c d) (y : ℝ → ℝ) :
    (∫ ω in cylinder B s y, discount B k d ω ∂μ) =
      ∫ ω in cylinder B s y, cutWeight B k c d ω ∂μ := by
  obtain ⟨j,hj,ht⟩ := approx_grid hc hd
  let r := GridWeight.grid c d
  let A := fun n => {ω | ∀ x ∈ s, orientation B (r n (j n x)) ω = y x}
  have hm (n : ℕ) : MeasurableSet (A n) := by
    simp only [A,ofPred_forall]
    exact s.measurableSet_biInter fun x _ =>
      P.history_sub _ _ (measurableSet_eq_fun (P.observed _) measurable_const)
  have he := P.history_sub d _ (P.sign_sub d _ (cylinder_seen B
    (fun x hx => ⟨hc.trans_le (hs x hx).1,(hs x hx).2⟩) y))

  have ha : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ cylinder B s y := by
    filter_upwards [P.path] with ω hw
    have hm' : ∀ᶠ n in atTop, ∀ x ∈ s, orientation B (r n (j n x)) ω = orientation B x ω := by
      rw [eventually_all_finset]
      intro x hx
      filter_upwards [ht x (hs x hx) _ hw] with n hn
      exact congrArg (fun v : ℝ => 2*v-1) hn
    exact hm'.mono fun n hn => ⟨fun h x hx => (hn x hx).symm.trans (h x hx),
      fun h x hx => (hn x hx).trans (h x hx)⟩
  have hm' : Measurable (discount B k d) :=
    ((((P.time_meas d).mul measurable_const).div_const _).neg).exp
  have h₁ := moving_tests (X := fun _ => discount B k d) (Y := discount B k d)
    hm he ha (fun _ => hm'.aemeasurable) (fun _ => P.discount_bound _ _)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  have h₂ := moving_tests hm he ha (X := estimate B k c d)
    (fun _ => (P.grid_meas _ _ _).aemeasurable)
    (fun n => Eventually.of_forall (estimate_bound hc hd hk B n)) (P.estimate_limit hc hd hk)
  apply tendsto_nhds_unique h₁
  apply h₂.congr
  intro n
  have hinc : StrictMono (r n) := strictMono_nat_of_lt_succ (GridWeight.grid_lt hd n)
  have hn := P.grid_integral hinc (by simpa [r]) hk (n+1) (hm n)
    (fun ω hw v hv x hx => (hv _ (hj n x)).trans (hw x hx))
  rw [show r n (n+1) = d from GridWeight.grid_end _ _ _] at hn
  exact hn.symm

assert_kernel_only Process.cut_law
end TetraStereo.Engine.RingSaddle.Wiener
