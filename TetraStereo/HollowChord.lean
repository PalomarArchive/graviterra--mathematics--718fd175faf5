module

public import TetraStereo.KernelOnly
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Vertical chords and the integer shear of their lifts

Work in coordinates adapted to a primitive direction. For a fixed nonzero
quotient direction v, only the diameter bounds in the directions (v,k)
are required. The proof gives a single shear valid for *all* displacements
above J v. Its strip width gives (3.1) of Liu, Tang, Tao and Zhang.
-/

open Set
open scoped Pointwise

namespace Hollow.Chord

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set (E × ℝ)} {x y v : E} {L J a b t : ℝ}

/-- A pair of witnesses suffices. No choice of extremal points is needed. -/
def level (K : Set (E × ℝ)) (t : ℝ) : Set E :=
  {x | ∃ a : ℝ, (x,a) ∈ K ∧ (x,a+t) ∈ K}

/-- Diameter tests along the integer lifts of v. -/
def liftBound (K : Set (E × ℝ)) (v : E) (L : ℝ) : Prop :=
  ∀ (k : ℤ) (s : ℝ), (s • v,s * k) ∈ K - K → s ≤ L

omit [AddCommGroup E] [Module ℝ E] in
theorem level_zero : level K 0 = Prod.fst '' K := by
  ext x
  constructor
  · rintro ⟨a,ha,_⟩
    exact ⟨(x,a),ha,rfl⟩
  · rintro ⟨⟨x,a⟩,ha,rfl⟩
    exact ⟨a,ha,by simpa using ha⟩

theorem level_mix (hK : Convex ℝ K) (hx : x ∈ level K a) (hy : y ∈ level K b)
    {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : r + q = 1) :
    r • x + q • y ∈ level K (r*a + q*b) := by
  obtain ⟨u,hu,hua⟩ := hx
  obtain ⟨w,hw,hwb⟩ := hy
  refine ⟨r*u + q*w, hK hu hw hr hq hs, ?_⟩
  rw [show r*u + q*w + (r*a + q*b) = r*(u+a) + q*(w+b) by ring]
  exact hK hua hwb hr hq hs

theorem level_convex (hK : Convex ℝ K) : Convex ℝ (level K t) := by
  intro x hx y hy r q hr hq hs
  simpa only [← add_mul, hs, one_mul] using level_mix hK hx hy hr hq hs

theorem homothety (hK : Convex ℝ K) (hx : x ∈ Prod.fst '' K) (hy : y ∈ level K L)
    (hL : 0 < L) (ht : 0 ≤ t) (htL : t ≤ L) :
    (1 - t/L) • x + (t/L) • y ∈ level K t := by
  rw [← level_zero] at hx
  have h := level_mix hK hx hy (sub_nonneg.mpr ((div_le_one hL).mpr htL))
    (div_nonneg ht hL.le) (sub_add_cancel _ _)
  simpa only [mul_zero, zero_add, div_mul_cancel₀ _ hL.ne'] using h

/-- An ordinate of the difference body at J v must miss a neighborhood of
every multiple of J. Interpolation gives the exact cost of correcting it. -/
theorem integer_gap (hK : Convex ℝ K) (hl : 0 < L) (hL : x ∈ level K L)
    (hd : liftBound K v L) (ha : (J • v,a) ∈ K - K) (k : ℤ) :
    J - L ≤ |J*k - a| := by
  obtain ⟨w,hw,hwL⟩ := hL
  let r := |J*k - a|
  have hr : 0 ≤ r := abs_nonneg _
  have hp := add_pos_of_pos_of_nonneg hl hr
  have haux : ∃ z : ℝ, ((0:E),z) ∈ K - K ∧ r*z = L*(J*k-a) := by
    rcases le_total 0 (J*k-a) with h | h
    · exact ⟨L, ⟨(x,w+L),hwL,(x,w),hw,Prod.ext (sub_self _) (add_sub_cancel_left _ _)⟩,
        by rw [show r = J*k-a from abs_of_nonneg h, mul_comm]⟩
    · exact ⟨-L, ⟨(x,w),hw,(x,w+L),hwL,Prod.ext (sub_self _)
        (show w - (w+L) = -L by ring)⟩, by rw [show r = -(J*k-a) from abs_of_nonpos h]; ring⟩
  obtain ⟨z,hz,he⟩ := haux
  have hc := convex_iff_div.mp (hK.sub hK) ha hz hl.le hr hp
  have hb : L/(L+r)*J ≤ L := by
    apply hd k
    change ((L/(L+r)) • (J • v) + (r/(L+r)) • (0:E),L/(L+r)*a + r/(L+r)*z) ∈ K - K at hc
    rw [smul_zero, add_zero, smul_smul, show L/(L+r)*a + r/(L+r)*z =
        L/(L+r)*J*k by field_simp; linarith only [he]] at hc
    exact hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hb
  change J - L ≤ r
  exact sub_le_iff_le_add'.mpr ((mul_le_mul_iff_right₀ hl).mp hb)

private theorem between (hK : Convex ℝ K) (ha : (x,a) ∈ K - K)
    (hb : (x,b) ∈ K - K) {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) : (x,c) ∈ K - K := by
  have h : Convex ℝ {r : ℝ | (x,r) ∈ K - K} := by
    intro u hu w hw p q hp hq he
    have hc := (hK.sub hK) (show (x,u) ∈ K - K from hu)
      (show (x,w) ∈ K - K from hw) hp hq he
    change (p • x + q • x, p • u + q • w) ∈ K - K at hc
    rwa [← add_smul, he, one_smul] at hc
  exact h.ordConnected.out (show a ∈ {r : ℝ | (x,r) ∈ K - K} from ha) hb ⟨hac,hcb⟩

/-- All lifts with this displacement lie in a single closed strip of
width 2L-J. The shear is common to all pairs of endpoints. -/
theorem common_shear (hK : Convex ℝ K) (hl : 0 < L) (hL : x ∈ level K L)
    (hd : liftBound K v L) (hJ : L < J) (ha : (J • v,a) ∈ K - K) :
    ∃ k : ℤ, ∀ b : ℝ, (J • v,b) ∈ K - K →
      (J*k + (J-L) ≤ b ∧ b ≤ J*(k+1)- (J-L)) := by
  have jp := hl.trans hJ
  let k := ⌊a/J⌋
  have h1 : J*k ≤ a := by rw [mul_comm]; exact (le_div_iff₀ jp).mp (Int.floor_le _)
  have h2 : a < J*(k+1) := by rw [mul_comm]; exact (div_lt_iff₀ jp).mp (Int.lt_floor_add_one _)
  have gap := fun {b : ℝ} (hb : (J • v,b) ∈ K - K) => integer_gap hK hl hL hd hb
  have avoid : ∀ m : ℤ, (J • v,J*m) ∉ K - K := by
    intro m hm
    have hh := gap hm m
    rw [sub_self, abs_zero] at hh
    linarith
  refine ⟨k, fun b hb => ⟨?_,?_⟩⟩
  · have h : J*k < b := lt_of_not_ge fun h => avoid k (between hK hb ha h h1)
    have hh := gap hb k
    rw [abs_of_neg (sub_neg.mpr h)] at hh
    linarith
  · have h : b < J*(k+1) := by
      apply lt_of_not_ge
      intro h
      apply avoid (k+1)
      rw [Int.cast_add, Int.cast_one]
      exact between hK ha hb h2.le h
    have hh := gap hb (k+1)
    rw [Int.cast_add, Int.cast_one, abs_of_pos (sub_pos.mpr h)] at hh
    linarith

/-- Asymmetric extension of the estimate for equal-length endpoint fibres. -/
theorem asymmetric (hK : Convex ℝ K) (hl : 0 < L) (hL : x ∈ level K L)
    (hd : liftBound K v L) (hJ : L < J)
    (hy : y ∈ level K a) (hz : y + J • v ∈ level K b) :
    J + a + b ≤ 2*L := by
  obtain ⟨u,hu,hua⟩ := hy
  obtain ⟨w,hw,hwb⟩ := hz
  have h1 : (J • v,w-(u+a)) ∈ K - K :=
    ⟨_,hw,_,hua,Prod.ext (add_sub_cancel_left _ _) rfl⟩
  have h2 : (J • v,w+b-u) ∈ K - K :=
    ⟨_,hwb,_,hu,Prod.ext (add_sub_cancel_left _ _) rfl⟩
  obtain ⟨k,hk⟩ := common_shear hK hl hL hd hJ h1
  linarith only [(hk _ h1).1, (hk _ h2).2]

theorem diameter (hK : Convex ℝ K) (hl : 0 < L) (hL : x ∈ level K L)
    (hd : liftBound K v L) (hy : y ∈ level K t) (hz : y + J • v ∈ level K t) :
    J ≤ max L (2*L - 2*t) := by
  rcases le_or_gt J L with h | h
  · exact h.trans (le_max_left _ _)
  · exact le_max_of_le_right (by linarith only [asymmetric hK hl hL hd h hy hz])

end Hollow.Chord
assert_kernel_only Hollow.Chord.level_zero
#print axioms Hollow.Chord.level_zero
assert_kernel_only Hollow.Chord.level_mix
#print axioms Hollow.Chord.level_mix
assert_kernel_only Hollow.Chord.level_convex
#print axioms Hollow.Chord.level_convex
assert_kernel_only Hollow.Chord.homothety
#print axioms Hollow.Chord.homothety
assert_kernel_only Hollow.Chord.integer_gap
#print axioms Hollow.Chord.integer_gap
assert_kernel_only Hollow.Chord.common_shear
#print axioms Hollow.Chord.common_shear
assert_kernel_only Hollow.Chord.asymmetric
#print axioms Hollow.Chord.asymmetric
assert_kernel_only Hollow.Chord.diameter
#print axioms Hollow.Chord.diameter
