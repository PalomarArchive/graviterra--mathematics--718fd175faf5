module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorThermal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replay of a nonuniform kick, drift, thermostat, drift, kick scheme
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split


/-- One Gaussian per velocity coordinate, with possibly nonuniform steps. The two
kick fields already include the step length. Coordinates may be fully coupled.
The schedule here is fixed before sampling the bath. -/
structure Schedule (ι : Type*) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  decay : ι → ℕ → ℝ
  noise : ι → ℕ → ℝ
  before : ℕ → (ι → ℝ) → ι → ℝ
  after : ℕ → (ι → ℝ) → ι → ℝ
  hb : ∀ n, b n ≠ 0
  hn : ∀ i n, noise i n ≠ 0

abbrev Phase (ι : Type*) := (ι → ℝ) × (ι → ℝ)
abbrev Kicks (ι : Type*) := ι × ℕ → ℝ

namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι) (ξ : Kicks ι)


def speed (n : ℕ) (u : Phase ι) (i : ι) : ℝ := u.2 i + S.before n u.1 i

def step (n : ℕ) (u : Phase ι) (ζ : ι → ℝ) : Phase ι :=
  let w := S.speed n u
  let v := fun i => S.decay i n * w i + S.noise i n * ζ i
  let q := fun i => u.1 i + S.a n * w i + S.b n * v i
  (q,fun i => v i + S.after n q i)

def orbit : ℕ → Phase ι
  | 0 => x
  | n+1 => S.step n (orbit n) (fun i => ξ (i,n))

def positions (n : ℕ) : ι → ℝ := (S.orbit x ξ (n+1)).1

/-- The displacement of the two positions just before the first thermostat. -/
def delta (i : ι) : ℝ := x.1 i - y.1 i + S.a 0 * (S.speed 0 x i - S.speed 0 y i)

/-- Gap in post-force velocities if we insist on the same subsequent positions. -/
def gap (i : ι) : ℕ → ℝ
  | 0 => S.speed 0 x i - S.speed 0 y i
  | 1 => -(S.delta x y i / S.b 0)
  | n+2 => -(S.a (n+1) / S.b (n+1)) * gap i (n+1)

def shift (t : ι × ℕ) : ℝ :=
  let i := t.1
  let n := t.2
  (S.decay i n * S.gap x y i n - S.gap x y i (n+1)) / S.noise i n


private lemma compare (n : ℕ) :
    (S.orbit x ξ (n+1)).1 = (S.orbit y (S.shift x y + ξ) (n+1)).1 ∧
    ∀ i, (S.orbit x ξ (n+1)).2 i - (S.orbit y (S.shift x y + ξ) (n+1)).2 i =
      S.gap x y i (n+1) := by
  let u := S.orbit x ξ
  let v := S.orbit y (S.shift x y + ξ)
  suffices H : ∀ k, (u k).1 = (v k).1 ∨ k = 0 →
      (∀ i, S.speed k (u k) i - S.speed k (v k) i = S.gap x y i k) →
      (u (k+1)).1 = (v (k+1)).1 ∧
      ∀ i, (u (k+1)).2 i - (v (k+1)).2 i = S.gap x y i (k+1) by
    induction n with
    | zero => exact H 0 (.inr rfl) (fun i => rfl)
    | succ n ih =>
      obtain ⟨he,hg⟩ := ih
      exact H (n+1) (.inl he) fun i => by
        simp only [speed, show (u (n+1)).1 = (v (n+1)).1 from he, add_sub_add_right_eq_sub,
          show (u (n+1)).2 i - (v (n+1)).2 i = _ from hg i]
  intro k hk hs
  let f := fun (w : Phase ι) (η : Kicks ι) i =>
    S.decay i k * S.speed k w i + S.noise i k * η (i,k)
  have hw (i : ι) : f (u k) ξ i - f (v k) (S.shift x y + ξ) i = S.gap x y i (k+1) := by
    simp only [f, Pi.add_apply, shift]
    rw [← hs i]
    have hn := S.hn i k
    field_simp
    ring
  have he : (u (k+1)).1 = (v (k+1)).1 := by
    funext i
    change (u k).1 i + S.a k * S.speed k (u k) i + S.b k * f (u k) ξ i =
      (v k).1 i + S.a k * S.speed k (v k) i + S.b k * f (v k) (S.shift x y + ξ) i
    have hb := S.hb k
    have hc : (u k).1 i - (v k).1 i + S.a k * S.gap x y i k +
        S.b k * S.gap x y i (k+1) = 0 := by
      cases k with
      | zero =>
        simp only [u,v,orbit,gap,delta]
        field_simp
        ring
      | succ k =>
        rw [hk.resolve_right (Nat.succ_ne_zero k), gap]
        field_simp
        ring
    rw [← hw i, ← hs i] at hc
    exact sub_eq_zero.mp (by convert hc using 1; ring)
  refine ⟨he, fun i => ?_⟩
  change f (u k) ξ i + S.after k (u (k+1)).1 i -
      (f (v k) (S.shift x y + ξ) i + S.after k (v (k+1)).1 i) = _
  rw [he, add_sub_add_right_eq_sub]
  exact hw i

/-- A single deterministic translation of the whole array of bath kicks replays
every subsequent position exactly, even with coupled nonlinear forces. -/
theorem replay (ξ : Kicks ι) : S.positions x ξ = S.positions y (S.shift x y + ξ) :=
  funext fun n => (S.compare x y ξ n).1

/-- Reconstruct the velocity recursively for a specified launch. -/
def rewind (q : ℕ → ι → ℝ) : ℕ → Phase ι
  | 0 => x
  | n+1 =>
    let u := rewind q n
    (q n,fun i =>
      (q n i - u.1 i - S.a n * S.speed n u i) / S.b n + S.after n (q n) i)

def read (q : ℕ → ι → ℝ) (t : ι × ℕ) : ℝ :=
  let u := S.rewind x q t.2
  let v := S.rewind x q (t.2+1)
  (v.2 t.1 - S.after t.2 (q t.2) t.1 - S.decay t.1 t.2 * S.speed t.2 u t.1) /
    S.noise t.1 t.2


theorem rewind_positions (n : ℕ) : S.rewind x (S.positions x ξ) n = S.orbit x ξ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rewind, ih]
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [positions, orbit, step]
    have hb := S.hb n
    field_simp
    ring

theorem recover : Function.LeftInverse (S.read x) (S.positions x) := by
  intro w
  funext t
  simp only [read,rewind_positions,positions, orbit, step]
  have hn := S.hn t.1 t.2
  field_simp
  ring

assert_kernel_only replay
assert_kernel_only rewind_positions
assert_kernel_only recover

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
