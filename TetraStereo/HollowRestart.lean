module

public import TetraStereo.KernelOnly
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restarting a hollow projection argument

The inputs are explicit geometric facts, collected in Laws. No hypothesis
about nonprojectability passes to a fibre. At each successful extension the
next lattice point is chosen in an image of the original polytope.

For rank j, mass is u^(j+1) times the least normalized volume of a rank j
lattice image. Top mass is the scaled normalized volume of the body itself.
-/

namespace Hollow

def f (u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => f u j * (f u j + 1)

theorem compose (u i j : ℕ) : f (f u i) j = f u (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, f, ih, ← f.eq_2]; rfl

structure Data where
  d : ℕ
  u : ℕ
  mass : ℕ → ℚ
  pos : 1 ≤ d
  grid : 1 ≤ u

namespace Data

def target (X : Data) : ℚ := (f X.u (X.d-1) : ℚ)^2
def large (X : Data) : Prop := X.target ≤ X.mass X.d
def small (X : Data) (j : ℕ) : Prop := X.mass j ≤ f X.u j
def narrow (X : Data) : Prop := X.mass 1 < (X.u : ℚ) * (X.u + 2 : ℚ)

structure Step (X Y : Data) (n : ℕ) : Prop where
  dim : X.d = n + Y.d
  change : Y.u = f X.u n
  lift : ∀ j, 0 < j → j ≤ Y.d → X.mass (n+j) ≤ Y.mass j
  strict : X.mass n ≠ f X.u n → ∀ j, 0 < j → j ≤ Y.d → X.mass (n+j) < Y.mass j

variable {X Y : Data} {n j : ℕ}

theorem Step.target_eq (h : Step X Y n) : Y.target = X.target := by
  have := Y.pos
  unfold target
  rw [h.change, compose, show n + (Y.d - 1) = X.d - 1 by have := h.dim; omega]

theorem Step.large_child (h : Step X Y n) (hx : X.large) : Y.large := by
  unfold large
  rw [h.target_eq]
  have z := h.lift Y.d Y.pos le_rfl
  rw [← h.dim] at z
  exact le_trans hx z

theorem Step.lift_small (h : Step X Y n) (hj : 0 < j) (le : j ≤ Y.d)
    (s : Y.small j) : X.small (n+j) := by
  unfold small at *
  rw [h.change,compose] at s
  exact (h.lift j hj le).trans s

end Data

/-- Explicit interface to the geometric portion of the proof.
The predicate 'inside' concerns a minimum-volume image at the given rank. -/
structure Laws where
  body : Data → Prop
  inside : Data → ℕ → Prop
  interval : ∀ X, body X → X.d = 1 → X.mass 1 ≤ X.target
  wide : ∀ X, body X → 2 ≤ X.d → X.large → ¬ X.narrow →
    ∃ j, 1 ≤ j ∧ j < X.d ∧ X.small j
  slice : ∀ X, body X → 2 ≤ X.d → X.narrow → ¬ X.small 1 →
    ∃ Y, body Y ∧ Data.Step X Y 1
  restart : ∀ X, body X → ∀ n, 1 ≤ n → n < X.d → X.small n → inside X n →
    ∃ Y, body Y ∧ Data.Step X Y n

namespace Laws
open Data

variable (L : Laws) {X : Data}

/-- Even without a nonprojectability assumption, a large hollow body of
rank at least two admits a small proper image. -/
theorem escape {X : Data} (hb : L.body X) (big : X.large) (hd : 2 ≤ X.d) :
    ∃ j, 1 ≤ j ∧ j < X.d ∧ X.small j := by
  by_cases h : X.small 1
  · exact ⟨1,le_rfl,hd,h⟩
  by_cases nw : X.narrow
  · obtain ⟨Y,hy,step⟩ := L.slice X hb hd nw h
    have dim := step.dim
    have by' := step.large_child big
    have dy : 2 ≤ Y.d := by
      by_contra! lt
      have one : Y.d = 1 := by have := Y.pos; omega
      have le := L.interval Y hy one
      have z := step.strict (ne_of_gt (lt_of_not_ge h)) 1 (by decide) one.ge
      rw [show 1+1 = X.d by omega] at z
      rw [step.target_eq] at le
      exact (not_lt_of_ge big) (lt_of_lt_of_le z le)
    obtain ⟨j,hj,hj',s⟩ := escape (X := Y) hy by' dy
    exact ⟨1+j,by omega,by omega,step.lift_small hj hj'.le s⟩
  exact L.wide X hb hd big nw
termination_by X.d
decreasing_by omega

/-- The restart is always in X. Every small image lies exactly at threshold
if X is large. A terminal direction of rank d-1 is forced. -/
theorem climb (hb : L.body X) (big : X.large)
    (all : ∀ i, 1 ≤ i → i < X.d → L.inside X i)
    (n : ℕ) (pos : 1 ≤ n) (lt : n < X.d) (sm : X.small n) :
    X.mass X.d = X.target ∧ X.mass n = f X.u n ∧
    X.mass (X.d-1) = f X.u (X.d-1) := by
  obtain ⟨Y,hy,step⟩ := L.restart X hb n pos lt sm (all n pos lt)
  have dim := step.dim
  by_cases dy : Y.d = 1
  · have vol := L.interval Y hy dy
    rw [step.target_eq] at vol
    have top : n+1 = X.d := by omega
    have lift := step.lift 1 (by decide) dy.ge
    rw [top] at lift
    have eq : X.mass n = f X.u n := by
      by_contra ne
      have z := step.strict ne 1 (by decide) dy.ge
      rw [top] at z
      exact (not_lt_of_ge big) (z.trans_le vol)
    exact ⟨le_antisymm (lift.trans vol) big,eq,by rwa [show X.d-1 = n by omega]⟩
  obtain ⟨j,hj,hj',s⟩ := L.escape hy (step.large_child big) (by have := Y.pos; omega)
  obtain ⟨eq,level,last⟩ := climb hb big all (n+j) (by omega) (by omega)
    (step.lift_small hj hj'.le s)
  refine ⟨eq,?_,last⟩
  by_contra ne
  have z := step.strict ne j hj hj'.le
  unfold small at s
  rw [step.change,compose] at s
  exact (ne_of_lt (z.trans_le s)) level
termination_by X.d - n
decreasing_by omega

theorem bound (hb : L.body X) (all : ∀ i, 1 ≤ i → i < X.d → L.inside X i) :
    X.mass X.d ≤ X.target := by
  by_cases h : X.d = 1
  · rw [h]; exact L.interval X hb h
  by_contra! gt
  obtain ⟨n,hn,lt,s⟩ := L.escape hb gt.le (by have := X.pos; omega)
  exact gt.ne (L.climb hb gt.le all n hn lt s).1.symm

theorem extremal (hb : L.body X) (hd : 2 ≤ X.d)
    (all : ∀ i, 1 ≤ i → i < X.d → L.inside X i) (big : X.large) :
    X.mass X.d = X.target ∧ X.mass (X.d-1) = f X.u (X.d-1) ∧
    ∀ i, 1 ≤ i → i < X.d → (f X.u i : ℚ) ≤ X.mass i := by
  obtain ⟨n,hn,lt,s⟩ := L.escape hb big hd
  obtain ⟨eq,_,last⟩ := L.climb hb big all n hn lt s
  refine ⟨eq,last,fun i hi hi' => ?_⟩
  by_contra! small
  exact small.ne (L.climb hb big all i hi hi' small.le).2.1

end Laws
end Hollow

assert_kernel_only Hollow.compose
assert_kernel_only Hollow.Laws.escape
assert_kernel_only Hollow.Laws.climb
assert_kernel_only Hollow.Laws.bound
assert_kernel_only Hollow.Laws.extremal

#print axioms Hollow.Laws.extremal
#print axioms Hollow.Laws.bound
