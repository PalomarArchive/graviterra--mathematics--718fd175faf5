module

public import TetraStereo.Combinatorics.UniversalMolClarProductWedge

@[expose] public section

/-! # Conjugation in a spin frame

Two orthonormal bases lie in a common real plane up to individual
row phases. The determinant proof also covers coincident axes.
-/
namespace TetraStereo.Clar.Plane
open Product
open scoped ComplexConjugate Classical
noncomputable section

abbrev Axis := Bool → Bra
def inner (r s : Bra) := conj (r false) * s false + conj (r true) * s true
def Ortho (A : Axis) : Prop :=
  ∀ x y, inner (A x) (A y) = if x = y then 1 else 0

def det (A : Axis) := wedge (A false) (A true)
def x (A : Axis) (r : Bra) := wedge r (A true)
def y (A : Axis) (r : Bra) := wedge (A false) r

theorem Ortho.det_ne {A : Axis} (h : Ortho A) : det A ≠ 0 := by
  have k : conj (det A) * det A =
      inner (A false) (A false) * inner (A true) (A true) -
      inner (A false) (A true) * inner (A true) (A false) := by
    simp only [det,wedge,inner,map_sub,map_mul]
    ring
  unfold Ortho at h
  simp [h] at k
  intro hz
  simp [hz] at k

theorem expand (A : Axis) (r : Bra) (i : Bool) :
    x A r * A false i + y A r * A true i = det A * r i := by
  cases i <;> simp only [x,y,det,wedge] <;> ring

theorem Ortho.in_frame {A : Axis} (h : Ortho A) (r s : Bra) :
    conj (x A r) * x A s + conj (y A r) * y A s = conj (det A) * det A * inner r s := by
  let f (r : Bra) : Bra := fun i => x A r * A false i + y A r * A true i
  have k : inner (f r) (f s) =
      conj (x A r) * x A s * inner (A false) (A false) +
      conj (x A r) * y A s * inner (A false) (A true) +
      conj (y A r) * x A s * inner (A true) (A false) +
      conj (y A r) * y A s * inner (A true) (A true) := by
    simp only [inner,f,map_add,map_mul]
    ring
  unfold Ortho at h
  simp [h] at k
  rw [←k]
  simp only [inner,f,expand,map_mul]
  ring

theorem plucker (A : Axis) (r s : Bra) :
    x A r * y A s - y A r * x A s = det A * wedge r s := by
  simp only [x,y,det,wedge]
  ring

assert_kernel_only Ortho.det_ne
assert_kernel_only Ortho.in_frame
assert_kernel_only plucker
end
end TetraStereo.Clar.Plane
