module

public import TetraStereo.Engine.RingRotorSplitInverseFinite
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# Infinite inverse clock: prefix convergence, recursion and uniqueness

No bound on the positive coefficient sequence is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse
open Bridge Filter
open scoped Topology

def window (S : ℕ → Pair) : ℕ → ℕ → Curve
  | _, 0 => fun _ => 0
  | i, n+1 => add (S i) (window S (i+1) n)

theorem window_regular (S : ℕ → Pair) (i n : ℕ) : Regular (window S i n) := by
  induction n generalizing i with
  | zero => exact record_regular []
  | succ n ih => exact add_regular (S i) (ih (i+1))

theorem window_mono (S : ℕ → Pair) (i : ℕ) {x : ℝ} (hx : 0 < x) :
    Monotone (fun n => window S i n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero => exact (window_regular S i 1).1 x hx
  | succ n ih =>
    have ha := (window_regular S (i+1) (n+1)).1 x hx
    have hb := (window_regular S (i+1) n).1 x hx
    have hw := sub_nonneg.mpr (ih (i+1))
    change add (S i) (window S (i+1) n) x ≤ add (S i) (window S (i+1) (n+1)) x
    unfold add
    rw [← sub_nonneg,difference (S i) hx ha hb]
    exact div_nonneg (mul_nonneg (sq_nonneg _) hw) (by positivity)

theorem window_bound (S : ℕ → Pair) (i n : ℕ) {x : ℝ} (hx : 0 < x) :
    window S i n x ≤ (S i).v ^ 2 + (S i).u ^ 2 / x := by
  cases n with
  | zero => simp only [window]; positivity
  | succ n =>
    have h := (step_minimum (S i).v (S i).u 1 hx
      ((window_regular S (i+1) n).1 x hx)).2 (Set.mem_range_self 0)
    simpa [window,add,cost] using h

def infoAt (S : ℕ → Pair) (i : ℕ) (x : ℝ) := ⨆ n : ℕ, window S i n x

theorem converges (S : ℕ → Pair) (i : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => window S i n x) atTop (𝓝 (infoAt S i x)) := by
  apply tendsto_atTop_ciSup (window_mono S i hx)
  exact ⟨_,by rintro _ ⟨n,rfl⟩; exact window_bound S i n hx⟩

theorem info_regular (S : ℕ → Pair) (i : ℕ) : Regular (infoAt S i) := by
  constructor
  · intro x hx
    exact ge_of_tendsto (converges S i hx)
      (Eventually.of_forall fun n => (window_regular S i n).1 x hx)
  intro x y hx hxy
  have h := converges S i hx
  have k := converges S i (hx.trans_le hxy)
  exact ⟨le_of_tendsto_of_tendsto k h
      (Eventually.of_forall fun n => ((window_regular S i n).2 x y hx hxy).1),
    le_of_tendsto_of_tendsto (h.const_mul x) (k.const_mul y)
      (Eventually.of_forall fun n => ((window_regular S i n).2 x y hx hxy).2)⟩

theorem unfold_infoAt (S : ℕ → Pair) (i : ℕ) :
    Agree (infoAt S i) (add (S i) (infoAt S (i+1))) := by
  intro x hx
  have h := converges S (i+1) hx
  have hn := (info_regular S (i+1)).1 x hx
  have hstep : Tendsto (fun n => step (S i).v x (S i).u (window S (i+1) n x))
      atTop (𝓝 (step (S i).v x (S i).u (infoAt S (i+1) x))) := by
    unfold step
    exact (tendsto_const_nhds.add (h.const_mul _)).div
      (tendsto_const_nhds.add (h.const_mul x)) (by positivity)
  exact tendsto_nhds_unique ((converges S i hx).comp (tendsto_add_atTop_nat 1)) hstep

theorem info_pos (S : ℕ → Pair) (i : ℕ) : Pos (infoAt S i) := by
  intro x hx
  rw [unfold_infoAt S i x hx]
  exact add_pos _ (info_regular S _) x hx

theorem peel {S T : ℕ → Pair} {i : ℕ} (h : Agree (infoAt S i) (infoAt T i)) :
    S i = T i ∧ Agree (infoAt S (i+1)) (infoAt T (i+1)) := by
  have he : Agree (add (S i) (infoAt S (i+1))) (add (T i) (infoAt T (i+1))) := by
    intro x hx
    rw [← unfold_infoAt S i x hx, ← unfold_infoAt T i x hx, h x hx]
  have eq := identify (info_regular S _) (info_pos T _) he
  rw [← eq] at he
  exact ⟨eq,strip _ (info_regular S _) (info_regular T _) he⟩

theorem infinite_iff (S T : ℕ → Pair) : Agree (infoAt S 0) (infoAt T 0) ↔ S = T := by
  refine ⟨fun h => ?_,by rintro rfl; exact fun _ _ => rfl⟩
  have hp (i : ℕ) : Agree (infoAt S i) (infoAt T i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact (peel ih).2
  exact funext (fun i => (peel (hp i)).1)

theorem finite_ne_infinite (l : List Pair) (S : ℕ → Pair) (i : ℕ) :
    ¬ Agree (record l) (infoAt S i) := by
  induction l generalizing i with
  | nil => exact fun h => (info_pos S i 1 one_pos).ne (h 1 one_pos)
  | cons p l ih =>
    intro h
    have he : Agree (add p (record l)) (add (S i) (infoAt S (i+1))) :=
      fun x hx => (h x hx).trans (unfold_infoAt S i x hx)
    have eq := identify (record_regular l) (info_pos S _) he
    rw [← eq] at he
    exact ih (i+1) (strip _ (record_regular _) (info_regular S _) he)

assert_kernel_only window_regular
assert_kernel_only window_mono
assert_kernel_only window_bound
assert_kernel_only converges
assert_kernel_only info_regular
assert_kernel_only unfold_infoAt
assert_kernel_only info_pos
assert_kernel_only peel
assert_kernel_only infinite_iff
assert_kernel_only finite_ne_infinite

end TetraStereo.Engine.RingSaddle.Inverse
end
