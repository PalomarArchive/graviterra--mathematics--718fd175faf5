module

public import TetraStereo.Engine.RingRotorSplitForced
public import TetraStereo.Engine.RingRotorSplitExcursion

@[expose] public section

/-! # Physical information under split exchange and fixed noise
All information values below are expectations of squared derivatives of
log likelihoods under the forced record laws. The infinite values are
limits of finite information, as in the exchange theorem.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set Bridge Filter Topology Mirror

namespace Scheme
variable (M : Scheme) (q d : ℝ)

theorem fixed {e : ℝ} (he : 0 ≤ e) (rs : List ℝ) :
    M.information (rs.map fun r => (r,e)) q d = info M.a e rs := by
  have h : valid (rs.map fun r => (r,e)) := by
    intro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact he
  rw [M.information_eq h]
  clear h
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [precision, info, ih]

def calibrated (t : ℝ) (rs : List ℝ) :=
  M.information (rs.map fun r => (r,t*weight M.a r)) q d

theorem calibrated_eq {t : ℝ} (ha : 0 ≤ M.a) (ht : 0 < t) {rs : List ℝ}
    (hr : ∀ r ∈ rs, 0 < r) : M.calibrated q d t rs = (pair M.a t rs).1 := by
  have h : valid (rs.map fun r => (r,t*weight M.a r)) := by
    intro p hp
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hp
    exact (epos ha ht (hr r hm)).le
  rw [calibrated, M.information_eq h]
  clear h hr
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [precision, pair, ih]

/-- The other drift length is supplied as the second drift for the
exchanged scheme. Arbitrary changes to the known kicks are harmless. -/
theorem exchange (N : Scheme) (hna : N.a = M.a)
    {t : ℝ} (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t) {rs : List ℝ}
    (hr : ∀ r ∈ rs, 0 < r) :
    rate M.a t < 1 ∧
    gap M.a t (M.calibrated q d t rs) (N.calibrated q d t (flip rs)) ∈
      Icc 0 (rate M.a t ^ rs.length * (1/t)) := by
  rw [M.calibrated_eq q d ha ht hr, N.calibrated_eq q d (hna.symm ▸ ha) ht (flip_pos hr),
    hna, forward_flip _ _ hr]
  exact ⟨rate_lt ha hlt ht, gap_bounds ha ht hr⟩

def limit (t : ℝ) (r : ℕ → ℝ) := ⨆ n, M.calibrated q d t (initial r n)

theorem curve {t : ℝ} (ha : 0 ≤ M.a) (ht : 0 < t)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) :
    (fun n => M.calibrated q d t (initial r n)) = value M.a t r :=
  funext fun n => M.calibrated_eq q d ha ht (initial_pos hr n)

theorem limit_eq {t : ℝ} (ha : 0 ≤ M.a) (ht : 0 < t)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) : M.limit q d t r = total M.a t r :=
  congrArg iSup (M.curve q d ha ht hr)

theorem tends {t : ℝ} (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) :
    Tendsto (fun n => M.calibrated q d t (initial r n)) atTop (𝓝 (M.limit q d t r)) := by
  rw [M.curve q d ha ht hr, M.limit_eq q d ha ht hr]
  exact converges ha hlt ht hr

theorem limit_exchange (N : Scheme) (hna : N.a = M.a)
    {t : ℝ} (ha : 0 ≤ M.a) (hlt : M.a < 1) (ht : 0 < t)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) :
    (M.limit q d t r + offset M.a) * (N.limit q d t (dual r) + offset M.a) =
      1/t + offset M.a ^ 2 := by
  rw [M.limit_eq q d ha ht hr, N.limit_eq q d (hna.symm ▸ ha) ht (dual_pos hr), hna]
  exact infinite_product ha hlt ht hr

theorem position_variance (a b : ℝ) (hb : b ≠ 0) :
    b^2*weight M.a (a/b) =
    ((1+M.a)^2*(a+b)^2 + (1-M.a)^2*(a-b)^2)/4 := by
  unfold weight
  field_simp
  ring

end Scheme
end TetraStereo.Engine.RingSaddle.Launch
