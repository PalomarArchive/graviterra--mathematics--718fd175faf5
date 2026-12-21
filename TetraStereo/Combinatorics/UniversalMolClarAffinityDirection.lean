module

public import TetraStereo.Combinatorics.UniversalMolClarProductWedge

@[expose] public section

/-! # Bloch directions of rank-one outcomes -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

/-- A real three-vector. Directions of zero effects may be zero. -/
structure Dir where
  x : ℝ
  y : ℝ
  z : ℝ

def inner (u v : Dir) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

def flip (u : Dir) : Dir := ⟨-u.x,-u.y,-u.z⟩

@[simp] theorem inner_flip_left (u v : Dir) : inner (flip u) v = - inner u v := by
  simp only [inner,flip]
  ring

@[simp] theorem inner_flip_right (u v : Dir) : inner u (flip v) = - inner u v := by
  simp only [inner,flip]
  ring

theorem inner_upper {u v : Dir} (a : inner u u ≤ 1) (b : inner v v ≤ 1) :
    inner u v ≤ 1 := by
  unfold inner at *
  nlinarith [sq_nonneg (u.x-v.x),sq_nonneg (u.y-v.y),sq_nonneg (u.z-v.z)]

theorem inner_lower {u v : Dir} (a : inner u u ≤ 1) (b : inner v v ≤ 1) :
    -1 ≤ inner u v := by
  have t := inner_upper (u := flip u) (by simpa using a) b
  rw [inner_flip_left] at t
  linarith

abbrev Bra := Bool → ℂ

def weight (a : Bra) : ℝ := (Complex.normSq (a false) + Complex.normSq (a true)) / 2

def raw (a : Bra) : Dir :=
  ⟨(conj (a false)*a true).re, (conj (a false)*a true).im,
    (Complex.normSq (a false) - Complex.normSq (a true)) / 2⟩

def direction (a : Bra) : Dir :=
  ⟨(raw a).x / weight a, (raw a).y / weight a, (raw a).z / weight a⟩

theorem weight_ge (a : Bra) : 0 ≤ weight a :=
  div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)

theorem raw_sq (a : Bra) : inner (raw a) (raw a) = weight a ^ 2 := by
  simp [inner,raw,weight,Complex.normSq_apply]
  ring

theorem direction_le (a : Bra) : inner (direction a) (direction a) ≤ 1 := by
  by_cases h : weight a = 0
  · simp [direction,h,inner]
  have e : inner (direction a) (direction a) =
      inner (raw a) (raw a) / weight a ^ 2 := by
    simp only [direction,inner]
    ring
  rw [e,raw_sq,div_self (pow_ne_zero _ h)]

theorem weighted (a : Bra) : weight a * inner (direction a) (direction a) = weight a := by
  by_cases h : weight a = 0
  · simp [h]
  have e : inner (direction a) (direction a) =
      inner (raw a) (raw a) / weight a ^ 2 := by
    simp only [direction,inner]
    ring
  rw [e,raw_sq,div_self (pow_ne_zero _ h),mul_one]

theorem scales (a : Bra) : weight a * (direction a).x = (raw a).x ∧
    weight a * (direction a).y = (raw a).y ∧ weight a * (direction a).z = (raw a).z := by
  by_cases h : weight a = 0
  · have e := raw_sq a
    rw [h] at e
    unfold inner at e
    have z : (raw a).x = 0 ∧ (raw a).y = 0 ∧ (raw a).z = 0 := by
      refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (raw a).x,sq_nonneg (raw a).y,
        sq_nonneg (raw a).z]
    simpa only [h,zero_mul,eq_comm] using z
  simp [direction,mul_div_cancel₀ _ h]

theorem inner_scale (a b : Bra) : weight a * weight b * inner (direction a) (direction b) =
    inner (raw a) (raw b) := by
  unfold inner
  rw [←(scales a).1,←(scales a).2.1,←(scales a).2.2,
      ←(scales b).1,←(scales b).2.1,←(scales b).2.2]
  ring

assert_kernel_only inner_scale

end
end TetraStereo.Clar.Affinity
