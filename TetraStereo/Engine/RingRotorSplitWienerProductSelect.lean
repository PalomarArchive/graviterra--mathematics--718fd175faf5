module

public import TetraStereo.Engine.RingRotorSplitWienerProductPrior

@[expose] public section

/-!
# A countable choice of conditioned identities

At a fixed resolution the conditioning field selects one deterministic
identity from a countable family. No conditional identity at a stopping
level is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}


variable {G : MeasurableSpace Ω} {A : Set Ω}

theorem select_meas {X : ℕ → Ω → ℝ} {i : Ω → ℕ} (hi : Measurable[m] i)
    (hx : ∀ j, Measurable[m] (X j)) : Measurable[m] (fun ω => X (i ω) ω) := by
  have hm : Measurable (fun p : ℕ × Ω => X p.1 p.2) :=
    measurable_from_prod_countable_right hx
  exact hm.comp (hi.prodMk measurable_id)

theorem select_bound {X : ℕ → Ω → ℝ} (i : Ω → ℕ)
    (hb : ∀ j, ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ 1) : ∀ᵐ ω ∂μ, ‖X (i ω) ω‖ ≤ 1 :=
  (ae_all_iff.mpr hb).mono fun ω hw => hw (i ω)

theorem select_integral {X Y : ℕ → Ω → ℝ} {i : Ω → ℕ}
    (hg : G ≤ m) (ha : MeasurableSet[G] A) (hi : Measurable[G] i)
    (hx : Integrable (fun ω => X (i ω) ω) μ) (hy : Integrable (fun ω => Y (i ω) ω) μ)
    (h : ∀ j, ∀ U : Set Ω, MeasurableSet[G] U →
      (∫ ω in U, X j ω ∂μ) = ∫ ω in U, Y j ω ∂μ) :
    (∫ ω in A, X (i ω) ω ∂μ) = ∫ ω in A, Y (i ω) ω ∂μ := by
  let D (j : ℕ) := A ∩ {ω | i ω = j}
  have hd (j : ℕ) : MeasurableSet[G] (D j) := ha.inter (hi (measurableSet_singleton _))
  have hm (j : ℕ) := hg _ (hd j)
  have hp : Pairwise (fun a b => Disjoint (D a) (D b)) :=
    fun _ _ hn => Set.disjoint_left.mpr fun _ hw hv => hn (hw.2.symm.trans hv.2)
  have he : A = ⋃ j, D j := by ext; simp [D]
  rw [he,integral_iUnion hm hp hx.integrableOn,integral_iUnion hm hp hy.integrableOn]
  refine tsum_congr fun j => ?_
  have hh (F : ℕ → Ω → ℝ) :
      (∫ ω in D j, F (i ω) ω ∂μ) = ∫ ω in D j, F j ω ∂μ := by
    apply setIntegral_congr_fun (hm j)
    intro ω hw
    exact congrArg (fun n => F n ω) hw.2
  rw [hh X,hh Y,h _ _ (hd j)]

variable [IsProbabilityMeasure μ]

theorem select_limit {X Y : ℕ → ℕ → Ω → ℝ} {i : ℕ → Ω → ℕ} {x y : Ω → ℝ}
    (hg : G ≤ m) (ha : MeasurableSet[G] A) (hi : ∀ n, Measurable[G] (i n))
    (hx : ∀ n j, Measurable[m] (X n j)) (hy : ∀ n j, Measurable[m] (Y n j))
    (hxb : ∀ n j, ∀ᵐ ω ∂μ, ‖X n j ω‖ ≤ 1) (hyb : ∀ n j, ∀ᵐ ω ∂μ, ‖Y n j ω‖ ≤ 1)
    (h : ∀ n j, ∀ U : Set Ω, MeasurableSet[G] U →
      (∫ ω in U, X n j ω ∂μ) = ∫ ω in U, Y n j ω ∂μ)
    (hxt : ∀ᵐ ω ∂μ, Tendsto (fun n => X n (i n ω) ω) atTop (𝓝 (x ω)))
    (hyt : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n (i n ω) ω) atTop (𝓝 (y ω))) :
    (∫ ω in A, x ω ∂μ) = ∫ ω in A, y ω ∂μ := by
  let : MeasurableSpace Ω := m
  have hmx n := (select_meas ((hi n).mono hg le_rfl) (hx n)).aestronglyMeasurable (μ := μ)
  have hmy n := (select_meas ((hi n).mono hg le_rfl) (hy n)).aestronglyMeasurable (μ := μ)
  have hbx n := select_bound (i n) (hxb n)
  have hby n := select_bound (i n) (hyb n)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ.restrict A) (fun _ => 1)
    (fun n => (hmx n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (hbx n))
    (ae_restrict_of_ae hxt)
  have hu := tendsto_integral_of_dominated_convergence (μ := μ.restrict A) (fun _ => 1)
    (fun n => (hmy n).restrict) (integrable_const _) (fun n => ae_restrict_of_ae (hby n))
    (ae_restrict_of_ae hyt)
  apply tendsto_nhds_unique ht
  refine hu.congr fun n => Eq.symm ?_
  exact select_integral hg ha (hi n) (Integrable.of_bound (hmx n) _ (hbx n))
    (Integrable.of_bound (hmy n) _ (hby n)) (h n)

assert_kernel_only select_limit
end TetraStereo.Engine.RingSaddle.Wiener
