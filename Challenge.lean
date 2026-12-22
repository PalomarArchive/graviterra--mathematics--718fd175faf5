module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Information in one exact split Langevin record

The observed positions start at step 1. The bath coordinates are independent
standard normal variables. The two velocity increments may couple the spatial
coordinates. They are fixed measurable functions of position at each step.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory

namespace TetraStereo.Engine.RingSaddle

namespace GaussianBound

variable {ι : Type*}

abbrev white (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

end GaussianBound

namespace Split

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
variable {ι : Type*} (S : Schedule ι) (x : Phase ι) (ξ : Kicks ι)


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

def Regular : Prop := (∀ n, Measurable (S.before n)) ∧ ∀ n, Measurable (S.after n)

def law : Measure (ℕ → ι → ℝ) :=
  (GaussianBound.white (ι × ℕ)).map (S.positions x)

def population (π : Measure (Phase ι)) : Measure (ℕ → ι → ℝ) :=
  (π.prod (GaussianBound.white (ι × ℕ))).map (fun z => S.positions z.1 z.2)

/-- This coefficient is the paper's c(i,n+1) times (-1)^n b(0).
The constant multiplier is nonzero and the sign vanishes on squaring. -/
def exposure (i : ι) (n : ℕ) : ℝ :=
  ((S.a (n+1) / S.b (n+1) + S.decay i (n+1)) / S.noise i (n+1)) *
    ∏ k ∈ Finset.range n, -(S.a (k+1) / S.b (k+1))

def visible (i : ι) : Prop := ¬ Summable fun n => S.exposure i n ^ 2

/-- The visible coordinates of the position just before the first thermostat. -/
def kept (i : {i // S.visible i}) : ℝ := x.1 i + S.a 0 * S.speed 0 x i

end Schedule
end Split
end TetraStereo.Engine.RingSaddle

namespace ExactLaunch

open TetraStereo.Engine.RingSaddle TetraStereo.Engine.RingSaddle.Split

/-- Pairwise equivalence or singularity, simultaneous recovery, the criterion
for measurable launch observables and the extension to independent ensembles. -/
theorem classification {ι : Type*} [Finite ι] (S : Schedule ι) (hm : S.Regular)
    {Y : Type*} [MeasurableSpace Y] :
    (∀ x y : Phase ι,
      ((S.law x ≪ S.law y ∧ S.law y ≪ S.law x) ↔ S.kept x = S.kept y) ∧
      (S.law x ⟂ₘ S.law y ↔ S.kept x ≠ S.kept y)) ∧
    (∃ D : (ℕ → ι → ℝ) → ({i // S.visible i} → ℝ), Measurable D ∧
      ∀ᵐ w ∂GaussianBound.white (ι × ℕ), ∀ u, D (S.positions u w) = S.kept u) ∧
    (∀ f : Phase ι → Y, Measurable f →
      ((∃ D : (ℕ → ι → ℝ) → Y, Measurable D ∧ ∀ u, ∀ᵐ q ∂S.law u, D q = f u) ↔
        ∀ u v, S.kept u = S.kept v → f u = f v)) ∧
    (∀ π ρ : Measure (Phase ι), SFinite π → SFinite ρ →
      (S.population π ≪ S.population ρ ↔ π.map S.kept ≪ ρ.map S.kept) ∧
      (S.population π ⟂ₘ S.population ρ ↔ π.map S.kept ⟂ₘ ρ.map S.kept)) := by
  sorry

end ExactLaunch
