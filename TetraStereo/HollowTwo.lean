module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A two-dimensional kernel over a quotient with one interior lattice point

W and V are normalized quotient and total volumes. C is the ordinary
area of the central polygon. The supporting affine function has first
and second moments A₁ and A₂ with the factorials absorbed. The next
two Sylvester thresholds are G and G*(G+1).

The bound uses a single square. Expanding its positive square root as
A₁ + A₁/W allows one term to use A₁ ≤ G² and the other to use A₁ ≤ W*G.
All geometric inequalities remain explicit inputs.
-/

namespace Hollow.Two

/-- An open interval avoiding all integers lies between consecutive
integers. This also determines its endpoints at equality. -/
theorem hollow_interval {l r : ℝ} (h : ∀ z : ℤ, l < z → (z : ℝ) < r → False) :
    r-l ≤ 1 ∧ (r-l = 1 → ∃ z : ℤ, l = z ∧ r = (z : ℝ)+1) := by
  have lo := Int.floor_le l
  have hi : r ≤ (⌊l⌋ : ℝ) + 1 := by
    by_contra! e
    apply h (⌊l⌋+1)
    · push_cast
      exact Int.lt_floor_add_one l
    · push_cast
      exact e
  exact ⟨by linarith, fun eq => ⟨⌊l⌋,by linarith,by linarith⟩⟩

/-- The refined normalized volume estimate, with the refined count in
the form m*(r-l)-1, pins both endpoints whenever V reaches g². -/
theorem refined_interval {l r m V g : ℝ}
    (h : ∀ z : ℤ, l < z → (z : ℝ) < r → False)
    (mp : 0 < m) (gp : 0 < g) (bound : m*V ≤ (m*(r-l)-1+1)*g^2) :
    V ≤ g^2 ∧ (V = g^2 → ∃ z : ℤ, l = z ∧ r = (z : ℝ)+1) := by
  have v : V ≤ (r-l)*g^2 := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [bound]
  obtain ⟨cap,rigid⟩ := hollow_interval h
  refine ⟨by linarith only [v,mul_le_mul_of_nonneg_right cap (sq_nonneg g)],?_⟩
  intro eq
  apply rigid
  apply le_antisymm cap
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos gp)).mp
  linarith only [eq,v]

structure Bounds (W G C A₁ A₂ V : ℝ) : Prop where
  quotient : 0 < W
  scale : 0 < G
  first_nonneg : 0 ≤ A₁
  second_nonneg : 0 ≤ A₂
  plane : 2*C ≤ (W+1)^2/W
  cone : A₁ ≤ W^2
  lift : A₁ ≤ G^2
  berwald : W*A₂ ≤ A₁^2
  fubini : V ≤ 2*C*A₂

namespace Bounds

variable {W G C A₁ A₂ V : ℝ} (h : Bounds W G C A₁ A₂ V)
include h

/-- Combine (1) and (3) before any first moment estimate. -/
theorem compressed : V ≤ (A₁ + A₁/W)^2 := by
  have wp := h.quotient
  calc
    V ≤ 2*C*A₂ := h.fubini
    _ ≤ (W+1)^2/W*A₂ := mul_le_mul_of_nonneg_right h.plane h.second_nonneg
    _ ≤ (W+1)^2/W*(A₁^2/W) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ wp).mpr (by linarith only [h.berwald])) (by positivity)
    _ = _ := by field_simp

/-- The two sharper estimates behind (4), simultaneously. -/
theorem estimates : V ≤ W^2*(W+1)^2 ∧ V ≤ G^4*(1+1/W)^2 := by
  have wp := h.quotient
  have ap := h.first_nonneg
  have mono : ∀ B : ℝ, A₁ ≤ B → V ≤ (B*(1+1/W))^2 := by
    intro B up
    apply h.compressed.trans
    apply pow_le_pow_left₀ (by positivity)
    rw [show A₁+A₁/W = A₁*(1+1/W) by ring]
    exact mul_le_mul_of_nonneg_right up (by positivity)
  constructor
  · apply (mono _ h.cone).trans_eq
    field_simp
  · apply (mono _ h.lift).trans_eq
    ring

theorem mixed : A₁/W ≤ G := by
  apply (div_le_iff₀ h.quotient).mpr
  rcases le_total W G with l | l
  · linarith only [h.cone,mul_le_mul_of_nonneg_right l h.quotient.le]
  · linarith only [h.lift,mul_le_mul_of_nonneg_left l h.scale.le]

theorem bound : V ≤ (G*(G+1))^2 := by
  have pos : 0 ≤ A₁+A₁/W := add_nonneg h.first_nonneg
    (div_nonneg h.first_nonneg h.quotient.le)
  exact h.compressed.trans (pow_le_pow_left₀ pos
    (show A₁+A₁/W ≤ G*(G+1) by linarith only [h.lift,h.mixed]) 2)

/-- Every loss must vanish independently. No volume-classification
statement or planar equality classification is assumed. -/
theorem rigid (eq : V = (G*(G+1))^2) :
    W = G ∧ 2*C = (W+1)^2/W ∧ A₁ = W^2 ∧ A₂ = W^3 ∧ V = 2*C*A₂ := by
  have wp := h.quotient
  have gp := h.scale
  have pos : 0 ≤ A₁+A₁/W := add_nonneg h.first_nonneg
    (div_nonneg h.first_nonneg wp.le)
  have peak : G*(G+1) ≤ A₁+A₁/W := by
    by_contra! lt
    have gap := pow_lt_pow_left₀ lt pos (by decide : (2:ℕ) ≠ 0)
    exact gap.not_ge (eq ▸ h.compressed : (G*(G+1))^2 ≤ (A₁+A₁/W)^2)
  have a : A₁ = G^2 := by linarith only [peak,h.mixed,h.lift]
  have b : A₁/W = G := by linarith only [peak,h.mixed,h.lift]
  have wg : W = G := by
    apply mul_left_cancel₀ gp.ne'
    linarith only [a,(div_eq_iff wp.ne').mp b]
  clear b
  subst G
  have upper : A₂ ≤ W^3 := by
    apply (mul_le_mul_iff_right₀ wp).mp
    have i := h.berwald
    rw [a] at i
    linarith only [i]
  have vol : W^3*((W+1)^2/W) = (W*(W+1))^2 := by field_simp
  have cap : 0 < (W+1)^2/W := by positivity
  have pair : V ≤ (W+1)^2/W*A₂ :=
    h.fubini.trans (mul_le_mul_of_nonneg_right h.plane h.second_nonneg)
  have second : A₂ = W^3 := by
    apply le_antisymm upper
    apply (mul_le_mul_iff_right₀ cap).mp
    linarith only [vol,eq,pair]
  have area : 2*C = (W+1)^2/W := by
    apply le_antisymm h.plane
    apply (mul_le_mul_iff_left₀ (pow_pos wp 3)).mp
    have f := h.fubini
    rw [second] at f
    linarith only [eq,vol,f]
  exact ⟨rfl,area,a,second,by rw [area,second,mul_comm _ (W^3),vol,eq]⟩

theorem strict (ne : W ≠ G) : V < (G*(G+1))^2 :=
  lt_of_le_of_ne h.bound (fun eq => ne (h.rigid eq).1)

end Bounds

end Hollow.Two

assert_kernel_only Hollow.Two.hollow_interval
assert_kernel_only Hollow.Two.refined_interval
assert_kernel_only Hollow.Two.Bounds.compressed
assert_kernel_only Hollow.Two.Bounds.estimates
assert_kernel_only Hollow.Two.Bounds.mixed
assert_kernel_only Hollow.Two.Bounds.bound
assert_kernel_only Hollow.Two.Bounds.rigid
assert_kernel_only Hollow.Two.Bounds.strict
#print axioms Hollow.Two.hollow_interval
#print axioms Hollow.Two.refined_interval
#print axioms Hollow.Two.Bounds.estimates
#print axioms Hollow.Two.Bounds.bound
#print axioms Hollow.Two.Bounds.rigid
#print axioms Hollow.Two.Bounds.strict

namespace Hollow.Two

open MeasureTheory

/-- Integrated form of an affine support bound for a chord length. -/
theorem affine_cap {f : ℝ → ℝ} {l r a b : ℝ} (lr : l ≤ r)
    (hf : IntervalIntegrable f volume l r)
    (line : ∀ x ∈ Set.Icc l r, f x ≤ a+b*x) :
    2*(∫ x in l..r, f x) ≤ 2*(r-l)*a+b*(r^2-l^2) := by
  have ca : IntervalIntegrable (fun _ : ℝ => a) volume l r :=
    continuous_const.intervalIntegrable _ _
  have cb : IntervalIntegrable (fun x : ℝ => b*x) volume l r :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  have t := intervalIntegral.integral_mono_on lr hf (ca.add cb) line
  rw [intervalIntegral.integral_add ca cb, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at t
  linarith only [t]

/-- One interior integer level, translated to zero. The two endpoint
distances are p ≤ q. The supporting chord at zero has length at most one.
The denominator bound supplies p ≥ 1/W. No planar shape theorem is used. -/
theorem one_level {f : ℝ → ℝ} {p q W b : ℝ} (hw : 1 < W) (hp : 1/W ≤ p)
    (order : p ≤ q) (hq : q ≤ 1)
    (hf : IntervalIntegrable f volume (-p) q)
    (nn : 0 ≤ f (-p)) (line : ∀ x ∈ Set.Icc (-p) q, f x ≤ 1+b*x) :
    2*(∫ x in (-p)..q, f x) ≤ (W+1)^2/W ∧
    (2*(∫ x in (-p)..q, f x) = (W+1)^2/W → p = 1/W ∧ q = 1) := by
  have wp : 0 < W := by linarith
  have pp := (div_pos zero_lt_one wp).trans_le hp
  have lr : -p ≤ q := by linarith
  have ab : b*p ≤ 1 := by linarith only [nn,line (-p) ⟨le_rfl,lr⟩]
  have area : 2*(∫ x in (-p)..q, f x) * p ≤ (p+q)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (affine_cap lr hf line) pp.le,
      mul_le_mul_of_nonneg_right ab (sub_nonneg.mpr (pow_le_pow_left₀ pp.le order 2))]
  have u : 0 < W-p := by linarith
  have v : 0 < 2*p+1+q := by linarith
  have pq := sub_nonneg.mpr ((div_le_iff₀ wp).mp hp)
  have sq := mul_nonneg pq u.le
  have tq := mul_nonneg (mul_nonneg wp.le (sub_nonneg.mpr hq)) v.le
  have bound := mul_le_mul_of_nonneg_right area wp.le
  constructor
  · rw [le_div_iff₀ wp]
    apply (mul_le_mul_iff_left₀ pp).mp
    linarith only [sq,tq,bound]
  intro eq
  rw [eq_div_iff wp.ne'] at eq
  have z := congrArg (fun t : ℝ => t*p) eq
  constructor
  · apply (eq_div_iff wp.ne').mpr
    by_contra e
    have pos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ((div_le_iff₀ wp).mp hp)
      (Ne.symm e))) u
    linarith only [z,bound,tq,pos]
  · by_contra e
    have pos := mul_pos (mul_pos wp (sub_pos.mpr (lt_of_le_of_ne hq e))) v
    linarith only [z,bound,sq,pos]

end Hollow.Two

assert_kernel_only Hollow.Two.affine_cap
assert_kernel_only Hollow.Two.one_level
#print axioms Hollow.Two.one_level

namespace Hollow.Two

open MeasureTheory

/-- Two supporting lines at successive integer levels. Splitting their
integrals at p/(p+q) gives an estimate independent of the intersection
of the lines. Here s = p+q is the amount by which the width exceeds one. -/
theorem split_caps {f : ℝ → ℝ} {p q s a b : ℝ} (pp : 0 < p) (qp : 0 < q)
    (es : s = p+q) (hf : IntervalIntegrable f volume (-p) (1+q))
    (left : ∀ x ∈ Set.Icc (-p) (1+q), f x ≤ 1+a*x)
    (right : ∀ x ∈ Set.Icc (-p) (1+q), f x ≤ (1+b)+(-b)*x) :
    (2*(∫ x in (-p)..(1+q), f x)-2*(1+s))*s^2 ≤
      (1-s^2)*(a*p^2+b*q^2) := by
  have sp : 0 < s := by linarith
  let t := p/s
  have tl : -p ≤ t := by unfold t; linarith only [pp, div_pos pp sp]
  have tr : t ≤ 1+q := by unfold t; rw [div_le_iff₀ sp]; nlinarith
  have lr := tl.trans tr
  have l : IntervalIntegrable f volume (-p) t := hf.mono_set (by
    rw [Set.uIcc_of_le tl, Set.uIcc_of_le lr]
    exact Set.Icc_subset_Icc le_rfl tr)
  have r : IntervalIntegrable f volume t (1+q) := hf.mono_set (by
    rw [Set.uIcc_of_le tr, Set.uIcc_of_le lr]
    exact Set.Icc_subset_Icc tl le_rfl)
  have first := affine_cap tl l (fun x hx => left x ⟨hx.1,hx.2.trans tr⟩)
  have last := affine_cap tr r (fun x hx => right x ⟨tl.trans hx.1,hx.2⟩)
  have area : 2*(∫ x in (-p)..(1+q), f x)-2*(1+s) ≤
      a*(t^2-p^2)+b*((1-t)^2-q^2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals l r]
    linarith only [first,last,es]
  have u : t*s = p := div_mul_cancel₀ p sp.ne'
  have v : (1-t)*s = q := by linarith only [u,es]
  apply (mul_le_mul_of_nonneg_right area (sq_nonneg s)).trans_eq
  linarith only [congrArg (fun z => a*z^2) u,congrArg (fun z => b*z^2) v]

/-- In the case of two or more interior integer levels choose consecutive
ones bracketing the midpoint and translate to 0 and 1. The endpoint
distances p and q satisfy |p-q| ≤ 1. Individual denominators ≤ W imply
p+q ≥ 2/W. Only a weak width cap below 8/3 is needed. -/
theorem two_levels {f : ℝ → ℝ} {p q W a b : ℝ} (wp : 3 ≤ W)
    (pp : 0 < p) (qp : 0 < q) (low : 1/W < p+q) (wide : p+q < 5/3)
    (ml : p ≤ 1+q) (mr : q ≤ 1+p)
    (hf : IntervalIntegrable f volume (-p) (1+q))
    (fl : 0 ≤ f (-p)) (fr : 0 ≤ f (1+q))
    (left : ∀ x ∈ Set.Icc (-p) (1+q), f x ≤ 1+a*x)
    (right : ∀ x ∈ Set.Icc (-p) (1+q), f x ≤ (1+b)+(-b)*x) :
    2*(∫ x in (-p)..(1+q), f x) < (W+1)^2/W := by
  let s := p+q
  have es : s = p+q := rfl
  have sp : 0 < s := by linarith
  have w : 0 < W := by linarith
  have lr : -p ≤ 1+q := by linarith
  have z := split_caps pp qp es hf left right
  rcases le_total s 1 with sm | sm
  · have ac : a*p ≤ 1 := by linarith only [fl,left (-p) ⟨le_rfl,lr⟩]
    have bc : b*q ≤ 1 := by linarith only [fr,right (1+q) ⟨lr,le_rfl⟩]
    have aux : a*p^2+b*q^2 ≤ s := by
      linarith only [es,mul_le_mul_of_nonneg_right ac pp.le,mul_le_mul_of_nonneg_right bc qp.le]
    have pos : 0 ≤ 1-s^2 := by nlinarith only [sp,sm]
    have iw : 1 < s*W := (div_lt_iff₀ w).mp low
    have gap := mul_pos (sub_pos.mpr iw) (show 0 < W-s by linarith)
    have bound := z.trans (mul_le_mul_of_nonneg_left aux pos)
    rw [lt_div_iff₀ w]
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos sp)).mp
    linarith only [mul_pos sp gap,mul_le_mul_of_nonneg_right bound w.le]
  have goal : 2*(1+s) < (W+1)^2/W := by
    rw [lt_div_iff₀ w]
    linarith only [mul_lt_mul_of_pos_right (show s < 5/3 by exact wide) w,
      mul_nonneg (sub_nonneg.mpr wp) (show 0 ≤ W-1/3 by linarith)]
  apply lt_of_le_of_lt _ goal
  rcases le_total a 0 with an | an
  · linarith only [affine_cap lr hf left,es,
      mul_nonpos_of_nonpos_of_nonneg an
        (mul_nonneg (show 0 ≤ 1+q+p by linarith) (sub_nonneg.mpr ml))]
  rcases le_total b 0 with bn | bn
  · linarith only [affine_cap lr hf right,es,
      mul_nonpos_of_nonpos_of_nonneg bn
        (mul_nonneg (show 0 ≤ 1+q+p by linarith) (sub_nonneg.mpr mr))]
  have nn : 0 ≤ a*p^2+b*q^2 := by positivity
  have u := z.trans (mul_nonpos_of_nonpos_of_nonneg (show 1-s^2 ≤ 0 by nlinarith only [sm]) nn)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos sp)).mp
  linarith only [u]

end Hollow.Two

assert_kernel_only Hollow.Two.split_caps
assert_kernel_only Hollow.Two.two_levels
#print axioms Hollow.Two.two_levels
