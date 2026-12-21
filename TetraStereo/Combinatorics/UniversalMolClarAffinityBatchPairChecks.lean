module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchPlane

@[expose] public section

/-! # Algebraic certificates for the three two-site geometries -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem cert01 {x y z w p q : ℝ}
    (h2 : nontrivial x y)
    (h3 : nontrivial z w)
    (h4 : nontrivial p q)
    (e23 : 4*w*y + 2*x*z = 0)
    (e24 : 8*p*x + 8*q*y = 0)
    (e34 : 8*p*z + 4*q*w = 0) : False := by
  obtain ⟨r3,m3,n3⟩ := perpendicular (a := 2*x) (b := 4*y) h3
    (by linarith only [e23])
  obtain ⟨r4,m4,n4⟩ := perpendicular (a := 8*x) (b := 8*y) h4
    (by linarith only [e24])
  let f34 (z₁ w₁ p₁ q₁ : ℝ) := 8*p₁*z₁ + 4*q₁*w₁
  have q34 : f34 (r3*z) (r3*w) (r4*p) (r4*q) = 0 := by
    unfold f34
    linear_combination r3*r4*e34
  rw [m3,n3,m4,n4] at q34
  unfold f34 at q34
  linarith only [nonzero_squares h2,sq_nonneg x,sq_nonneg y,q34]

assert_kernel_only cert01

theorem cert02 {x y z w p q : ℝ}
    (h1 : nontrivial x y)
    (h3 : nontrivial z w)
    (h5 : nontrivial p q)
    (e13 : 4*w*y + 2*x*z = 0)
    (e15 : 2*p*x + 2*q*y = 0)
    (e35 : 2*p*z + 4*q*w = 0) : False := by
  obtain ⟨r3,m3,n3⟩ := perpendicular (a := 2*x) (b := 4*y) h3
    (by linarith only [e13])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 2*x) (b := 2*y) h5
    (by linarith only [e15])
  let f35 (z₁ w₁ p₁ q₁ : ℝ) := 2*p₁*z₁ + 4*q₁*w₁
  have q35 : f35 (r3*z) (r3*w) (r5*p) (r5*q) = 0 := by
    unfold f35
    linear_combination r3*r5*e35
  rw [m3,n3,m5,n5] at q35
  unfold f35 at q35
  linarith only [nonzero_squares h1,sq_nonneg x,sq_nonneg y,q35]

assert_kernel_only cert02

theorem cert03 {x y z w p q u v : ℝ}
    (h1 : nontrivial x y)
    (h2 : nontrivial z w)
    (h4 : nontrivial p q)
    (h5 : nontrivial u v)
    (e12 : 2*w*y + 2*x*z = 0)
    (e14 : -2*p*x + 4*q*y = 0)
    (e15 : 2*u*x + 2*v*y = 0)
    (e24 : 2*p*z + 8*q*w = 0)
    (e45 : 2*p*u + 2*q*v = 0) : False := by
  obtain ⟨r2,m2,n2⟩ := perpendicular (a := 2*x) (b := 2*y) h2
    (by linarith only [e12])
  obtain ⟨r4,m4,n4⟩ := perpendicular (a := -2*x) (b := 4*y) h4
    (by linarith only [e14])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 2*x) (b := 2*y) h5
    (by linarith only [e15])
  let f24 (z₁ w₁ p₁ q₁ : ℝ) := 2*p₁*z₁ + 8*q₁*w₁
  have q24 : f24 (r2*z) (r2*w) (r4*p) (r4*q) = 0 := by
    unfold f24
    linear_combination r2*r4*e24
  rw [m2,n2,m4,n4] at q24
  unfold f24 at q24
  let f45 (p₁ q₁ u₁ v₁ : ℝ) := 2*p₁*u₁ + 2*q₁*v₁
  have q45 : f45 (r4*p) (r4*q) (r5*u) (r5*v) = 0 := by
    unfold f45
    linear_combination r4*r5*e45
  rw [m4,n4,m5,n5] at q45
  unfold f45 at q45
  linarith only [nonzero_squares h1,sq_nonneg x,sq_nonneg y,q24,q45]

assert_kernel_only cert03

end
end TetraStereo.Clar.Affinity.Batch
