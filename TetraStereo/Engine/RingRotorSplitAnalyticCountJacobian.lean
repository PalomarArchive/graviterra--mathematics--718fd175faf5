module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountVariation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Directional derivatives and local solvability

Shift a chosen log parameter by each component of the argument.
The positive clock constraints then hold globally.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Bridge Polynomial
open scoped Topology

variable {ι : Type*}

def Label.move (y : ι → ℝ) (a : Label ι) : Pair :=
  ⟨a.p.u * Real.exp (y a.i), a.p.v * Real.exp (y a.j),
    mul_pos a.p.hu (Real.exp_pos _), mul_pos a.p.hv (Real.exp_pos _)⟩

def move (l : List (Label ι)) (y : ι → ℝ) := l.map (Label.move y)

@[simp] theorem move_zero (l : List (Label ι)) : move l 0 = base l := by
  have he : Label.move (0:ι → ℝ) = Label.p := by
    funext a
    ext <;> simp [Label.move]
  simp [move,base,he]

theorem deriv_frac (l : List (Label ι)) (d : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (frac (move l (t • d))).P.eval x) ((change d l).P.eval x) 0 ∧
    HasDerivAt (fun t : ℝ => (frac (move l (t • d))).Q.eval x) ((change d l).Q.eval x) 0 := by
  induction l with
  | nil => simp [move,frac,change,hasDerivAt_const]
  | cons a l ih =>
    have hu : HasDerivAt (fun t : ℝ => (Label.move (t • d) a).u) (a.du d) 0 := by
      simpa [Label.move, Label.du] using
        (((hasDerivAt_id' (0:ℝ)).mul_const (d a.i)).exp.const_mul a.p.u)
    have hv : HasDerivAt (fun t : ℝ => (Label.move (t • d) a).v) (a.dv d) 0 := by
      simpa [Label.move, Label.dv] using
        (((hasDerivAt_id' (0:ℝ)).mul_const (d a.j)).exp.const_mul a.p.v)
    have h₁ := ((((hu.pow 2).add ((hv.pow 2).const_mul x)).mul ih.1).add
      (((hu.add hv).pow 2).mul ih.2))
    have h₂ := (((ih.2.add ih.1).mul_const x).add ih.2)
    simp only [show ∀ y, move (a::l) y = Label.move y a :: move l y from fun _ => rfl,
      frac,extend,change,eval_add,eval_mul,eval_C,eval_X]
    simpa [Label.move] using! And.intro h₁ h₂

theorem deriv_record (l : List (Label ι)) (d : ι → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => record (move l (t • d)) x)
      (- (cross l d).eval x / ((frac (base l)).Q.eval x)^2) 0 := by
  simp_rw [represented _ hx]
  have h := deriv_frac l d x
  have hh := h.1.div h.2 (by simpa using (nonneg (base l) hx.le).2.ne')
  convert hh using 1
  simp [cross]

variable [Fintype ι]

theorem smooth_frac (l : List (Label ι)) (x : ℝ) :
    ContDiff ℝ 1 (fun y => (frac (move l y)).P.eval x) ∧
    ContDiff ℝ 1 (fun y => (frac (move l y)).Q.eval x) := by
  induction l with
  | nil => simp [move,frac,contDiff_const]
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := ih
    simp only [show ∀ y, move (a::l) y = Label.move y a :: move l y from fun _ => rfl,
      frac,extend,eval_add,eval_mul,eval_C,eval_X,Label.move]
    constructor <;> fun_prop

def readings (l : List (Label ι)) (X : ι → ℝ) (y : ι → ℝ) (i : ι) :=
  record (move l y) (X i)

theorem smooth (l : List (Label ι)) {X : ι → ℝ} (hX : ∀ i, 0 < X i) :
    ContDiff ℝ 1 (readings l X) := by
  rw [contDiff_pi]
  intro i
  simp_rw [readings,represented _ (hX i)]
  exact (smooth_frac _ _).1.div (smooth_frac _ _).2 (fun _ => (nonneg _ (hX i).le).2.ne')

theorem jacobian {l : List (Label ι)} {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (hl : base l ≠ []) {s : Finset ℝ} (hs : ∀ x ∈ s, ∃ i, X i = x)
    (hc : s.card = 2*(base l).length - 1)
    (hker : ∀ d, cross l d = 0 → d = 0) :
    Function.Injective (fderiv ℝ (readings l X) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d hd
  have hh : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const d
  have hf := ((smooth l hX).differentiable one_ne_zero (0:ι → ℝ)).hasFDerivAt
  have hf' := hf.comp_hasDerivAt_of_eq 0 hh (by simp)
  rw [hd,hasDerivAt_pi] at hf'
  apply hker
  obtain ⟨ha,hb,hz⟩ := change_degrees l d
  apply tangent_zero hl _ hc ha hb hz
  · intro x hx
    obtain ⟨i,rfl⟩ := hs x hx
    have hn := (nonneg (base l) (hX i).le).2.ne'
    have he := (deriv_record l d (hX i)).unique (hf' i)
    symm
    simpa [cross,div_eq_zero_iff,hn,sub_eq_zero] using he
  · intro x hx
    obtain ⟨i,rfl⟩ := hs x hx
    exact hX i

theorem locally_onto {l : List (Label ι)} {X : ι → ℝ} (hX : ∀ i, 0 < X i)
    (hj : Function.Injective (fderiv ℝ (readings l X) 0)) :
    ∀ P : (ι → ℝ) → Prop, (∀ᶠ y in 𝓝 0, P y) →
    ∀ᶠ r in 𝓝 (readings l X 0), ∃ y, readings l X y = r ∧ P y := by
  intro P hP
  let D := fderiv ℝ (readings l X) 0
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hj).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (readings l X) (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 :=
    (smooth l hX).hasStrictFDerivAt one_ne_zero
  filter_upwards [hd.eventually_right_inverse,hd.localInverse_tendsto.eventually hP] with r hr hp
  exact ⟨_,hr,hp⟩

assert_kernel_only move_zero
assert_kernel_only deriv_frac
assert_kernel_only deriv_record
assert_kernel_only smooth_frac
assert_kernel_only smooth
assert_kernel_only jacobian
assert_kernel_only locally_onto
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
