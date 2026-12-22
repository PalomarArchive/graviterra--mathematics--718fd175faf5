module

public import TetraStereo.Engine.RingRotorSplitMirror
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# The exchange identity for infinite clocks

The values here are scalar innovation minima. Both infinite values are
constructed as suprema of finite prefixes. No probabilistic assumption on the
clock and no convergence hypothesis are needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Mirror
open Bridge Filter Topology

def flip (rs : List ℝ) := rs.map (fun r => 1 / r)

theorem flip_pos {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r) : ∀ r ∈ flip rs, 0 < r := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact one_div_pos.mpr (h _ hr)

theorem flip_twice (rs : List ℝ) : flip (flip rs) = rs := by
  simp [flip]

theorem forward_flip {rs : List ℝ} (a t : ℝ) (h : ∀ r ∈ rs, 0 < r) :
    (pair a t (flip rs)).1 = (pair a t rs).2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self ..)
    have he : t * weight a (1/r) = (t * weight a r)/r^2 := by
      unfold weight
      field_simp
      ring
    change step a (t*weight a (1/r)) (1/r) (pair a t (flip rs)).1 =
      reverseStep a (t*weight a r) r (pair a t rs).2
    rw [he, swap hr, ih (fun s hs => h _ (List.mem_cons_of_mem _ hs))]

theorem epos {a t r : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) :
    0 < t * weight a r := by
  unfold weight
  positivity

theorem nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {rs : List ℝ}
    (h : ∀ r ∈ rs, 0 < r) : 0 ≤ (pair a t rs).1 := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hx := ih fun s hs => h _ (List.mem_cons_of_mem _ hs)
    have he := epos ha ht (h _ (List.mem_cons_self ..))
    dsimp only [pair, step]
    positivity

theorem step_mono {a e r x y : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hxy : x ≤ y) :
    step a e r x ≤ step a e r y := by
  have hy := hx.trans hxy
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg (r - a*e)) (sub_nonneg.mpr hxy)]

theorem append_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {rs ws : List ℝ}
    (h : ∀ r ∈ rs, 0 < r) (hw : ∀ r ∈ ws, 0 < r) :
    (pair a t rs).1 ≤ (pair a t (rs ++ ws)).1 := by
  induction rs with
  | nil => exact nonneg ha ht hw
  | cons r rs ih =>
    have hs : ∀ s ∈ rs, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    exact step_mono (epos ha ht (h _ (List.mem_cons_self ..))) (nonneg ha ht hs) (ih hs)

def rate (a t : ℝ) := max (a^2) (1/(1+t/2))

theorem rate_lt {a t : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) :
    rate a t < 1 := by
  exact max_lt (by nlinarith) ((div_lt_iff₀ (by positivity)).2 (by linarith))

theorem gap_bounds {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {rs : List ℝ}
    (h : ∀ r ∈ rs, 0 < r) :
    0 ≤ gap a t (pair a t rs).1 (pair a t rs).2 ∧
    gap a t (pair a t rs).1 (pair a t rs).2 ≤ rate a t ^ rs.length * (1/t) := by
  have he : 1 ≤ rate a t * (1 + t/2) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  exact (finite_product ha ht (le_max_left _ _) he rs h).2.2

def initial (r : ℕ → ℝ) (n : ℕ) := (List.range n).map r
def value (a t : ℝ) (r : ℕ → ℝ) (n : ℕ) := (pair a t (initial r n)).1
def total (a t : ℝ) (r : ℕ → ℝ) := ⨆ n, value a t r n
def dual (r : ℕ → ℝ) (i : ℕ) := 1 / r i

variable {a t : ℝ} {r : ℕ → ℝ}

theorem initial_pos (hr : ∀ i, 0 < r i) (n : ℕ) : ∀ z ∈ initial r n, 0 < z := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact hr i

theorem dual_pos (hr : ∀ i, 0 < r i) : ∀ i, 0 < dual r i :=
  fun i => one_div_pos.mpr (hr i)

theorem dual_value (hr : ∀ i, 0 < r i) (n : ℕ) :
    value a t (dual r) n = (pair a t (initial r n)).2 := by
  rw [← forward_flip a t (initial_pos hr n)]
  simp only [value, flip, initial, List.map_map]
  rfl

theorem increasing (ha : 0 ≤ a) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    Monotone (value a t r) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : initial r (n+1) = initial r n ++ [r n] := by
    simp [initial, List.range_succ]
  unfold value
  rw [h]
  exact append_le ha ht (initial_pos hr n) (by simp [hr n])

theorem offset_pos (ha : 0 ≤ a) (ha' : a < 1) : 0 < offset a := by
  unfold offset
  nlinarith

theorem bounded (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    BddAbove (Set.range (value a t r)) := by
  have hd := offset_pos ha ha'
  refine ⟨(1/t + offset a ^ 2) / offset a, ?_⟩
  rintro _ ⟨n,rfl⟩
  have hg := (gap_bounds ha ht (initial_pos hr n)).1
  have hx := nonneg ha ht (initial_pos hr n)
  have hy := nonneg ha ht (flip_pos (initial_pos hr n))
  rw [forward_flip _ _ (initial_pos hr n)] at hy
  unfold gap at hg
  unfold value
  rw [le_div_iff₀ hd]
  nlinarith only [hg, mul_nonneg hx hy, mul_nonneg hd.le hy, sq_nonneg (offset a)]

theorem converges (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    Tendsto (value a t r) atTop (𝓝 (total a t r)) :=
  tendsto_atTop_ciSup (increasing ha ht hr) (bounded ha ha' ht hr)

theorem infinite_product (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    (total a t r + offset a) * (total a t (dual r) + offset a) = 1/t + offset a ^ 2 := by
  have hq : 0 ≤ rate a t := (sq_nonneg a).trans (le_max_left _ _)
  have hzero : Tendsto (fun n : ℕ => rate a t ^ n * (1/t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq (rate_lt ha ha' ht)).mul_const (1/t)
  have hg (n : ℕ) : 0 ≤ gap a t (value a t r n) (value a t (dual r) n) ∧
      gap a t (value a t r n) (value a t (dual r) n) ≤ rate a t ^ n * (1/t) := by
    rw [dual_value hr]
    simpa [initial, value] using gap_bounds ha ht (initial_pos hr n)
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n => (hg n).1) (fun n => (hg n).2)
  have h := ((converges ha ha' ht hr).add_const (offset a)).mul
    ((converges ha ha' ht (dual_pos hr)).add_const (offset a))
  exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub h) hz)).symm

theorem partial_le (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) (n : ℕ) :
    value a t r n ≤ total a t r :=
  le_ciSup (bounded ha ha' ht hr) n

theorem total_pos (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    0 < total a t r := by
  refine lt_of_lt_of_le ?_ (partial_le ha ha' ht hr 1)
  change 0 < step a (t * weight a (r 0)) (r 0) 0
  have he := epos ha ht (hr 0)
  have h := hr 0
  unfold step
  positivity

def upper (a t : ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  (1/t + offset a ^ 2) / (value a t (dual r) n + offset a) - offset a

def certificate (a t : ℝ) (r : ℕ → ℝ) (n : ℕ) := value a t r n / upper a t r n

theorem upper_bound (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) (n : ℕ) :
    total a t r ≤ upper a t r n := by
  have hd := offset_pos ha ha'
  have hp := total_pos ha ha' ht hr
  have hv : 0 ≤ value a t (dual r) n := nonneg ha ht (initial_pos (dual_pos hr) n)
  unfold upper
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← infinite_product ha ha' ht hr]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (partial_le ha ha' ht (dual_pos hr) n) _)
    (by positivity)

/-- Any continuation of the given prefix respects the same unshifted certificate. -/
theorem every_continuation (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {n : ℕ} (h : initial r n = initial s n) :
    value a t r n ≤ total a t s ∧ total a t s ≤ upper a t r n ∧
    certificate a t r n ≤ value a t r n / total a t s := by
  have he : value a t r n = value a t s n := by rw [value, value, h]
  have hd : value a t (dual r) n = value a t (dual s) n := by
    rw [dual_value hr, dual_value hs, h]
  have hu : total a t s ≤ upper a t r n := by
    unfold upper
    rw [hd]
    exact upper_bound ha ha' ht hs n
  exact ⟨he.le.trans (partial_le ha ha' ht hs n), hu,
    div_le_div_of_nonneg_left (nonneg ha ht (initial_pos hr n)) (total_pos ha ha' ht hs) hu⟩

theorem certificate_limit (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    Tendsto (certificate a t r) atTop (𝓝 1) := by
  have hp := total_pos ha ha' ht hr
  have hd := offset_pos ha ha'
  have hy := total_pos ha ha' ht (dual_pos hr)
  have hn : total a t (dual r) + offset a ≠ 0 := by positivity
  have hu : Tendsto (upper a t r) atTop (𝓝 (total a t r)) := by
    have h := ((tendsto_const_nhds (x := 1/t + offset a ^ 2)).div
      ((converges ha ha' ht (dual_pos hr)).add_const (offset a)) hn).sub_const (offset a)
    have e : (1/t + offset a ^ 2) / (total a t (dual r) + offset a) - offset a =
        total a t r := by
      rw [← infinite_product ha ha' ht hr, mul_div_cancel_right₀ _ hn, add_sub_cancel_right]
    rw [e] at h
    exact h
  simpa only [div_self hp.ne'] using! (converges ha ha' ht hr).div hu hp.ne'

theorem pair_dominates (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    2 * total a t (fun _ => 1) ≤ total a t r + total a t (dual r) := by
  have hm := infinite_product ha ha' ht (r := fun _ => 1) (fun _ => one_pos)
  have h : dual (fun _ => 1) = (fun _ => 1) := by funext; simp [dual]
  rw [h, ← infinite_product ha ha' ht hr] at hm
  have hd := offset_pos ha ha'
  have hx := total_pos ha ha' ht hr
  have hy := total_pos ha ha' ht (dual_pos hr)
  have hz := total_pos ha ha' ht (r := fun _ => 1) (fun _ => one_pos)
  by_contra! hc
  nlinarith only [hm, sq_nonneg (total a t r - total a t (dual r)),
    mul_pos (sub_pos.mpr hc) (show 0 < 2 * total a t (fun _ => 1) +
      (total a t r + total a t (dual r)) + 4 * offset a by positivity)]

assert_kernel_only forward_flip
assert_kernel_only gap_bounds
assert_kernel_only increasing
assert_kernel_only converges
assert_kernel_only infinite_product
assert_kernel_only every_continuation
assert_kernel_only certificate_limit
assert_kernel_only pair_dominates
end TetraStereo.Engine.RingSaddle.Mirror
