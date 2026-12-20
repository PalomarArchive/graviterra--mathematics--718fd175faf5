module

public import TetraStereo.HollowHalfLow
public import TetraStereo.HollowHalfTail

@[expose] public section

/-! The width-two theorem for compact convex bodies. The original body
and every projected volume below are geometric, with no vertex grid
condition. All volumes are ordinary Lebesgue volumes. -/
open Set MeasureTheory
namespace Hollow.Half
open Diameter

variable {d : ℕ} {P : Set (Space d)} {X : ∀ i, Set (Space i)} {J : ℕ → ℝ}

/-- A volume lower bound on every proper lattice image. -/
def LargeImages (P : Set (Space d)) : Prop :=
  ∀ i, 2 ≤ i → i < d → ∀ g : Space d →ₗ[ℝ] Space i, g '' Lattice d = Lattice i →
    (f 2 i : ℝ) ≤ (weight i:ℝ) * volume.real (g '' P)

def Big (P : Set (Space d)) : Prop :=
  (f 2 (d-1):ℝ)^2 ≤ (weight d:ℝ)*volume.real P

noncomputable def V (X : ∀ i, Set (Space i)) (i : ℕ) := volume.real (X i)
noncomputable def μ (X : ∀ i, Set (Space i)) (i : ℕ) := Chord.radius (Lattice i) (X i)

theorem image_size (h : Chain P X J) (im : LargeImages P)
    {i : ℕ} (lo : 2 ≤ i) (lt : i < d) :
    (f 2 i : ℝ) ≤ (weight i:ℝ) * V X i := by
  obtain ⟨g,b,l⟩ := h.projected lt.le
  unfold V
  rw [← b]
  exact im i lo lt g l

theorem large (h : Chain P X J) (im : LargeImages P) (big : Big P)
    (i : ℕ) (lo : 2 ≤ i) (le : i ≤ d) :
    (f 2 (i-1):ℝ)^2 ≤ (weight i:ℝ) * V X i := by
  rcases eq_or_lt_of_le le with rfl|lt
  · unfold V
    rw [h.1]
    exact big
  refine le_trans ?_ (image_size h im lo lt)
  obtain _|i := i
  · omega
  rw [Nat.add_sub_cancel,f,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem tail (h : Chain P X J) (im : LargeImages P) (big : Big P)
    (hd : 4 ≤ d) (cv : Convex ℝ P) (full : (interior P).Nonempty)
    (hol : Disjoint (Lattice d) (interior P)) : Tail d (V X) J (μ X) := by
  refine ⟨?_,fun i hi => large h im big i (by omega),?_,?_,?_,?_,?_,?_⟩
  · unfold μ
    rw [h.1]
    exact Chord.hollow_radius periodic full cv hol
  · rintro (_|i) lo hi
    · omega
    exact (h.2 i hi).pos
  · rintro (_|i) lo hi
    · omega
    exact (h.2 i hi).diameter
  · rintro (_|i) lo hi
    · omega
    exact (h.2 i hi).drop
  · exact fun le => h.length (m:=3) le
  · rintro (_|i) lo hi
    · omega
    exact (h.2 i hi).volume
  · intro le count
    simpa only [Nat.cast_ofNat] using! (h.2 3 hd).torus 15 le 14 (by decide)
      (by simpa only [Nat.cast_ofNat] using! count)

theorem width (h : Chain P X J) (w : WidthAt P 2) {i : ℕ} (le : i ≤ d) :
    WidthAt (X i) 2 := by
  obtain ⟨g,b,l⟩ := h.projected le
  rw [← b]
  exact w.project g l

noncomputable def upper (a : ℝ) := 1 / (a-37/42)

theorem test (h : Chain P X J) (im : LargeImages P) (big : Big P)
    (w : WidthAt P 2) (hd : 3 ≤ d) (hk : IsCompact P)
    (cv : Convex ℝ P) (full : (interior P).Nonempty)
    ⦃a M : ℝ⦄ (ap : 9/10 ≤ a) (au : a ≤ 1) (av : a ≤ μ X 3)
    (low : 2*(3*a-1)^2 < a*((2*a-1)*(3*a)-2*a)*M)
    (high : 2*(a*upper a-1)^2 < a*((2*a-1)*(a*upper a)-2*a)*M) :
    V X 3 < M := by
  have s := h.2 2 hd
  have image : 21/8 ≤ volume.real (X 2) := by
    have z := image_size h im (i:=2) le_rfl hd
    norm_num [V,weight,f,Nat.factorial] at z
    linarith only [z]
  have y : μ X 2 ≤ 37/42 := ceiling s.compact s.convex s.full
    (width h w (by omega)) image
  have drop : μ X 3 ≤ μ X 2 + 1/J 3 := s.drop
  have bx : J 3 ≤ upper a := by
    apply (le_div_iff₀ (by linarith only [ap] : 0 < a-37/42)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ s.pos).mp (by linarith only [av,y,drop])
  have v : 18 ≤ volume.real (X 3) := by
    have z := large h im big 3 (by decide) hd
    norm_num [V,weight,f,Nat.factorial] at z
    linarith only [z]
  have body : IsCompact (X 3) ∧ Convex ℝ (X 3) ∧ (interior (X 3)).Nonempty := by
    rcases eq_or_lt_of_le hd with eq|lt
    · subst d
      rw [h.1]
      exact ⟨hk,cv,full⟩
    exact ⟨(h.2 3 lt).compact,(h.2 3 lt).convex,(h.2 3 lt).full⟩
  exact rank_three body.1 body.2.1 body.2.2 (width h w hd) v s.bound ap au av bx low high

theorem obstruction (hd : 2 ≤ d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice d) (interior P))
    (w : WidthAt P 2) (im : LargeImages P) :
    (weight d:ℝ)*volume.real P < (f 2 (d-1):ℝ)^2 := by
  by_contra! big
  rcases eq_or_lt_of_le hd with eq|le
  · subst d
    norm_num [weight,f,Nat.factorial] at big
    linarith only [rank_two hk cv full hol w,big]
  obtain ⟨X,J,h⟩ := chain hk cv full
  have a := test h im big w le hk cv full
  rcases eq_or_lt_of_le (show 3 ≤ d from le) with eq|lt
  · subst d
    have m : 1 ≤ μ X 3 := by
      unfold μ
      rw [h.1]
      exact Chord.hollow_radius periodic full cv hol
    have v : V X 3 < 18 := a (by norm_num) le_rfl m (by norm_num) (by norm_num [upper])
    have z := large h im big 3 (by decide) le_rfl
    norm_num [weight,f,Nat.factorial] at z
    linarith only [z,v]
  have r := tail h im big lt cv full hol
  have first : V X 3 < 133 := a le_rfl (by norm_num) (r.start lt)
    (by norm_num) (by norm_num [upper])
  have mid : 966/1000 ≤ μ X 3 := r.improve (y:=2250) lt first
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have next : V X 3 < 26 := a (by norm_num) (by norm_num) mid
    (by norm_num) (by norm_num [upper])
  have top : 992/1000 ≤ μ X 3 := r.improve (y:=5000) lt next
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have last : V X 3 < 75/4 := a (by norm_num) (by norm_num) top
    (by norm_num) (by norm_num [upper])
  have z := image_size h im (i:=3) (by decide) lt
  norm_num [weight,f,Nat.factorial] at z
  linarith only [last,z]

end Hollow.Half
assert_kernel_only Hollow.Half.image_size
assert_kernel_only Hollow.Half.large
assert_kernel_only Hollow.Half.tail
assert_kernel_only Hollow.Half.width
assert_kernel_only Hollow.Half.test
assert_kernel_only Hollow.Half.obstruction
#print axioms Hollow.Half.obstruction

namespace Hollow.Half
open Diameter

/-- A large width-two section yields a proper strictly small image.
The strict inequality has the exact weight required by interval lifting. -/
theorem small_image {d : ℕ} {P : Set (Space d)} (hd : 2 ≤ d)
    (hk : IsCompact P) (cv : Convex ℝ P) (full : (interior P).Nonempty)
    (hol : Disjoint (Lattice d) (interior P)) (w : WidthAt P 2) (big : Big P) :
    ∃ i, 2 ≤ i ∧ i < d ∧ ∃ g : Space d →ₗ[ℝ] Space i, g '' Lattice d = Lattice i ∧
      (weight i:ℝ)*volume.real (g '' P) < (f 2 i:ℝ) := by
  by_contra! all
  exact (obstruction hd hk cv full hol w all).not_ge big

end Hollow.Half
assert_kernel_only Hollow.Half.small_image
#print axioms Hollow.Half.small_image
