module

public import TetraStereo.KernelOnly
public import TetraStereo.Engine.RingRotorSplit
public import TetraStereo.Engine.RingRotorInnovation

@[expose] public section

/-!
# Exact discrimination by position records for nonuniform Langevin splitting
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory GaussianBound
namespace Schedule
variable {ι : Type*} (S : Schedule ι) (x y : Phase ι)

def Regular : Prop := (∀ n, Measurable (S.before n)) ∧ ∀ n, Measurable (S.after n)

lemma measurable_orbit (hm : S.Regular) (n : ℕ) :
    Measurable (fun w => S.orbit x w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hb := hm.1 n
    have ha := hm.2 n
    let w := fun ξ => S.orbit x ξ n
    have hu : Measurable w := ih
    have hv : Measurable (fun ξ => S.speed n (w ξ)) := by
      unfold speed
      exact Measurable.of_eval fun i => by fun_prop
    have hz : Measurable (fun ξ i => S.decay i n * S.speed n (w ξ) i +
        S.noise i n * ξ (i,n)) := Measurable.of_eval fun i => by fun_prop
    have hq : Measurable (fun ξ i => (w ξ).1 i + S.a n * S.speed n (w ξ) i +
        S.b n * (S.decay i n * S.speed n (w ξ) i + S.noise i n * ξ (i,n))) :=
      Measurable.of_eval fun i => by fun_prop
    exact hq.prodMk (hz.add (ha.comp hq))


lemma measurable_positions (hm : S.Regular) : Measurable (S.positions x) :=
  Measurable.of_eval fun n => (S.measurable_orbit x hm (n+1)).fst

lemma measurable_rewind (hm : S.Regular) (n : ℕ) :
    Measurable (fun q => S.rewind x q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hb := hm.1 n
    have ha := hm.2 n
    have hq := measurable_pi_apply (X := fun _ : ℕ => ι → ℝ) n
    simp only [rewind,speed]
    exact hq.prodMk (Measurable.of_eval fun i => by fun_prop)

lemma measurable_read (hm : S.Regular) : Measurable (S.read x) := by
  refine Measurable.of_eval fun i => ?_
  have hu := S.measurable_rewind x hm i.2
  have hv := S.measurable_rewind x hm (i.2+1)
  have hb := hm.1 i.2
  have ha := hm.2 i.2
  simp only [read,speed]
  fun_prop

def law (x : Phase ι) : Measure (ℕ → ι → ℝ) :=
  (white (ι × ℕ)).map (S.positions x)

theorem dichotomy (hm : S.Regular) :
    (S.law x ≪ S.law y ↔ Summable (fun t => S.shift x y t ^ 2)) ∧
    (S.law x ⟂ₘ S.law y ↔ ¬ Summable (fun t => S.shift x y t ^ 2)) :=
  innovation (S.measurable_positions y hm) (S.measurable_read y hm)
    (S.recover y) (S.replay x y)

assert_kernel_only measurable_orbit
assert_kernel_only measurable_positions
assert_kernel_only measurable_rewind
assert_kernel_only measurable_read
assert_kernel_only dichotomy

end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
