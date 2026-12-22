module

public import TetraStereo.Engine.RingRotorSplitExperiment

@[expose] public section

/-! # Borel kicks and the physical position record

The launch parameter d is v₀/σ. The second drift is bᵢ and the first is rᵢbᵢ.
A trajectory contains the new positions, starting at q₁, padded by zero.
The known q₀ is external. No differentiability of either kick is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set Bridge Filter Topology

structure Scheme where
  a : ℝ
  σ : ℝ
  b : ℕ → ℝ
  f : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  σpos : 0 < σ
  bpos : ∀ i, 0 < b i
  fmeas : ∀ i, Measurable (f i)
  gmeas : ∀ i, Measurable (g i)

namespace Scheme

variable (M : Scheme)

def trajectory : Schedule → ℕ → ℝ → ℝ → Bath → Record
  | [], _, _, _, _ => 0
  | (r,e)::xs, i, q, v, ω =>
    let w₀ := v + M.f i q
    let t := M.a*w₀ + M.σ*(ω 0).1
    let p := q + r*M.b i*w₀ + M.b i*t + M.b i*M.σ*Real.sqrt e*(ω 0).2
    push p (trajectory xs (i+1) p (t+M.g i p) (rest ω))

def advance (i : ℕ) (c p : ℝ) := M.a*c + M.g i p + M.f (i+1) p

def restore : Schedule → ℕ → ℝ → ℝ → Record → Record
  | [], _, _, _, _ => 0
  | (r,_)::xs, i, q, c, y =>
    let p := q + M.b i * (M.σ * y 0 + (r+M.a)*c)
    push p (restore xs (i+1) p (M.advance i c p) (rest y))

def adjust : Schedule → ℕ → ℝ → ℝ → Record → Record
  | [], _, _, _, _ => 0
  | (r,_)::xs, i, q, c, y =>
    push (((y 0-q)/M.b i - (r+M.a)*c)/M.σ)
      (adjust xs (i+1) (y 0) (M.advance i c (y 0)) (rest y))

variable {A : Type} [MeasurableSpace A]

@[fun_prop] theorem advance_meas {i : ℕ} {c p : A → ℝ} (hc : Measurable c) (hp : Measurable p) :
    Measurable (fun t => M.advance i (c t) (p t)) :=
  (((measurable_const.mul hc).add ((M.gmeas i).comp hp)).add ((M.fmeas (i+1)).comp hp))

theorem restore_meas (xs : Schedule) (i : ℕ) {q c : A → ℝ} {y : A → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.restore xs i (q t) (c t) (y t)) := by
  induction xs generalizing i q c y with
  | nil => exact measurable_const
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [restore]
    apply push_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem adjust_meas (xs : Schedule) (i : ℕ) {q c : A → ℝ} {y : A → Record}
    (hq : Measurable q) (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun t => M.adjust xs i (q t) (c t) (y t)) := by
  induction xs generalizing i q c y with
  | nil => exact measurable_const
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    simp only [adjust]
    apply push_meas
    · fun_prop
    · apply ih <;> fun_prop

theorem recover_score (xs : Schedule) (i : ℕ) (q c : ℝ) (y : Record) :
    score M.a xs (M.adjust xs i q c (M.restore xs i q c y)) = score M.a xs y := by
  induction xs generalizing i q c y with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    have hrest (b : ℝ) (s : Record) : rest (push b s) = s := rfl
    simp only [restore, adjust, hrest, push, score, ih]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (M.bpos i).ne',
      add_sub_cancel_right, mul_div_cancel_left₀ _ M.σpos.ne']

theorem physical (xs : Schedule) (i : ℕ) (q v d c : ℝ) (ω : Bath)
    (hv : v + M.f i q = M.σ*d + c) :
    M.trajectory xs i q v ω = M.restore xs i q c (read M.a xs d ω) := by
  induction xs generalizing i q v d c ω with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    have hrest (b : ℝ) (s : Record) : rest (push b s) = s := rfl
    simp only [trajectory, restore, read, hrest, push, hv]
    have he : q + r*M.b i*(M.σ*d+c) + M.b i*(M.a*(M.σ*d+c)+M.σ*(ω 0).1) +
        M.b i*M.σ*Real.sqrt e*(ω 0).2 =
        q + M.b i * (M.σ*((r+M.a)*d+(ω 0).1+Real.sqrt e*(ω 0).2)+(r+M.a)*c) := by ring
    rw [he]
    congr 1
    apply ih
    unfold advance
    ring


def positions (xs : Schedule) (q d : ℝ) :=
  (bath xs.length).map (M.trajectory xs 0 q (M.σ*d))

def statistic (xs : Schedule) (q : ℝ) : Record → ℝ :=
  score M.a xs ∘ M.adjust xs 0 q (M.f 0 q)

theorem position_law (xs : Schedule) (q d : ℝ) :
    M.positions xs q d = (law M.a xs d).map (M.restore xs 0 q (M.f 0 q)) := by
  have hm : Measurable (M.restore xs 0 q (M.f 0 q)) :=
    M.restore_meas xs 0 measurable_const measurable_const measurable_id
  rw [positions, law, Measure.map_map hm (read_meas ..)]
  exact congrArg (fun f => (bath xs.length).map f)
    (funext fun ω => M.physical xs 0 q (M.σ*d) d (M.f 0 q) ω rfl)

instance position_prob (xs : Schedule) (q d : ℝ) : IsProbabilityMeasure (M.positions xs q d) := by
  rw [M.position_law xs q d]
  infer_instance

theorem forced {xs : Schedule} (h : valid xs) (q : ℝ) :
    GaussianExperiment (M.positions xs q) (M.statistic xs q) (precision M.a xs) := by
  rw [funext (M.position_law xs q)]
  exact (experiment h M.a).transfer
    (M.restore_meas xs 0 measurable_const measurable_const measurable_id)
    ((score_meas ..).comp (M.adjust_meas xs 0 measurable_const measurable_const measurable_id))
    (M.recover_score xs 0 q (M.f 0 q))

def information (xs : Schedule) (q d : ℝ) :=
  ∫ y, (deriv (fun b => Real.log
    (tilt b (precision M.a xs) (M.statistic xs q y)).toReal) d)^2 ∂M.positions xs q d

theorem information_eq {xs : Schedule} (h : valid xs) (q d : ℝ) :
    M.information xs q d = precision M.a xs := (M.forced h q).fisher d

end Scheme


def segment (s : ℕ → ℝ × ℝ) : ℕ → ℕ → Schedule
  | _, 0 => []
  | i, n+1 => s i :: segment s (i+1) n

variable {s : ℕ → ℝ × ℝ}

theorem segment_valid (hs : ∀ i, 0 ≤ (s i).2) (i n : ℕ) : valid (segment s i n) := by
  induction n generalizing i with
  | zero => simp [segment, valid]
  | succ n ih =>
    simp only [valid, segment, List.forall_mem_cons]
    exact ⟨hs i, ih (i+1)⟩

theorem step_mono (a r : ℝ) {e x y : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) (h : x ≤ y) :
    step a e r x ≤ step a e r y := by
  have hy := hx.trans h
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg (r-e*a)) (sub_nonneg.mpr h)]

theorem prefix_mono (hs : ∀ i, 0 ≤ (s i).2) (a : ℝ) (i : ℕ) :
    Monotone (fun n => precision a (segment s i n)) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero => exact precision_nonneg (segment_valid hs i 1)
  | succ n ih =>
    exact step_mono a (s i).1 (hs i) (precision_nonneg (segment_valid hs (i+1) n)) (ih _)

theorem ceiling (hs : ∀ i, 0 ≤ (s i).2) (h : 0 < (s 0).2) (a : ℝ) (n : ℕ) :
    precision a (segment s 0 n) ≤ a^2+(s 0).1^2/(s 0).2 := by
  cases n with
  | zero => simp only [segment, precision]; positivity
  | succ n =>
    have hc := (step_minimum a (s 0).1 1 h (precision_nonneg (a := a)
      (segment_valid hs 1 n))).2 (Set.mem_range_self 0)
    change step a (s 0).2 (s 0).1 _ ≤ _
    simpa [cost] using hc

/-- Backward recursion for the physical record. Only the first step
needs a positive additional variance for the uniform ceiling. -/
theorem backward (M : Scheme) (q d : ℝ) (hs : ∀ i, 0 ≤ (s i).2) :
    (∀ n, M.information (segment s 0 n) q d = precision M.a (segment s 0 n)) ∧
    Monotone (fun n => M.information (segment s 0 n) q d) ∧
    (0 < (s 0).2 → ∃ J ≤ M.a^2 + (s 0).1^2/(s 0).2,
      Tendsto (fun n => M.information (segment s 0 n) q d) atTop (𝓝 J)) := by
  simp only [M.information_eq (segment_valid hs _ _) q d]
  refine ⟨fun _ => trivial, prefix_mono hs M.a 0, fun h => ?_⟩
  have ht := tendsto_atTop_ciSup (prefix_mono hs M.a 0)
    ⟨_, by rintro _ ⟨n,rfl⟩; exact ceiling hs h M.a n⟩
  exact ⟨_,le_of_tendsto ht (Eventually.of_forall (ceiling hs h M.a)),ht⟩

end TetraStereo.Engine.RingSaddle.Launch
