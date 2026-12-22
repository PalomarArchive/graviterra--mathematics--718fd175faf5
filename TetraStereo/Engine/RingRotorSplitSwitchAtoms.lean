module

public import TetraStereo.Engine.RingRotorSplitSwitchCell

@[expose] public section

/-! # A finite likelihood on a range grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

variable [IsProbabilityMeasure μ] {r : ℕ → ℝ} {y z : ℝ}

theorem Process.cell_law (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    (hk : 0 < k) (he : MeasurableSet[P.history c] E)
    (hy : y = -1 ∨ y = 1) (hz : z = -1 ∨ z = 1)
    (hx : ∀ ω ∈ E, orientation B c ω = y) {v : ℝ}
    (hv : (∫ ω in E, discount B k c ω ∂μ) = μ.real E * v) :
    (∫ ω in E ∩ {ω | orientation B d ω = z}, discount B k d ω ∂μ) =
    μ.real (E ∩ {ω | orientation B d ω = z}) * (v * GridWeight.cell k c d y z) := by
  have ha : 0 < 1-(c/d)^2 := sub_pos.mpr (pow_lt_one₀
    (div_pos hc (hc.trans hd)).le ((div_lt_one (hc.trans hd)).mpr hd) (by decide))
  have hb : 0 < 1+(c/d)^2 := by positivity
  rw [P.discount_step hc hd hk he hy hz hx,P.plain_step hc hd he hy hz hx,hv]
  have aux (a b : ℝ) (hb : 0 < b) : a/2 * (μ.real E * v) = μ.real E * (b/2) * (v * (a/b)) := by
    field_simp
  rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    norm_num [GridWeight.cell,GridWeight.flip,GridWeight.same] <;>
    (try simp only [← sub_eq_add_neg]) <;> first | exact aux _ _ ha | exact aux _ _ hb

def readings (B : ℝ → Ω → ℝ) (r y : ℕ → ℝ) (n : ℕ) :=
  {ω | ∀ i ≤ n, orientation B (r i) ω = y i}

omit m in
theorem readings_succ (B : ℝ → Ω → ℝ) (r y : ℕ → ℝ) (n : ℕ) :
    readings B r y (n+1) =
      readings B r y n ∩ {ω | orientation B (r (n+1)) ω = y (n+1)} := by
  ext ω
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h _ le_rfl⟩
  · intro h i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · exact h.2
    exact h.1 i (by omega)

omit [IsProbabilityMeasure μ] in
theorem Process.readings_known (P : Process μ ℱ B) (hr : StrictMono r)
    (y : ℕ → ℝ) (n : ℕ) : MeasurableSet[P.history (r n)] (readings B r y n) := by
  simp only [readings,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    P.history_mono (hr.monotone hi) _ (measurableSet_eq_fun (P.observed _) measurable_const)

def initialWeight (k c : ℝ) := 2/(1+cosh (k*c))

def gridEstimate (B : ℝ → Ω → ℝ) (k : ℝ) (r : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  initialWeight k (r 0) * GridWeight.weight k r (fun i => orientation B (r i) ω) n

theorem Process.readings_law (P : Process μ ℱ B) (hr : StrictMono r)
    (h0 : 0 < r 0) (hk : 0 < k) (y : ℕ → ℝ) (hy : ∀ i, y i = -1 ∨ y i = 1) (n : ℕ) :
    (∫ ω in readings B r y n, discount B k (r n) ω ∂μ) =
    μ.real (readings B r y n) * (initialWeight k (r 0) * GridWeight.weight k r y n) := by
  induction n with
  | zero =>
    simpa [readings,GridWeight.weight,initialWeight] using P.start_cell h0 hk (hy 0)
  | succ n ih =>
    have he := P.cell_law (h0.trans_le (hr.monotone (Nat.zero_le n))) (hr (Nat.lt_succ_self n))
      hk (P.readings_known hr y n) (hy n) (hy (n+1)) (fun _ hw => hw _ le_rfl) ih
    rw [readings_succ,he,GridWeight.weight,GridWeight.weight,Finset.prod_range_succ,mul_assoc]

assert_kernel_only Process.readings_law
end TetraStereo.Engine.RingSaddle.Wiener
