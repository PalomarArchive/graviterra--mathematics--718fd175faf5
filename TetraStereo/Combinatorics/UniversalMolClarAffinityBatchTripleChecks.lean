module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchPairChecks

@[expose] public section

/-! # Quadratic and cubic certificates for all three-site prefixes -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem cert012 {x y z w p q : ℝ}
    (h3 : nontrivial x y)
    (h4 : nontrivial z w)
    (h5 : nontrivial p q)
    (e34 : -4*w*x + 2*w*y + 8*x*z + 6*y*z = 0)
    (e35 : 8*p*x + 2*p*y + 2*q*y = 0)
    (e45 : 4*p*w + 2*p*z + 2*q*w - 4*q*z = 0)
    (e345 : 8*p*w*x + 4*p*w*y - 8*p*y*z + 8*q*w*x - 12*q*y*z = 0) : False := by
  obtain ⟨r4,m4,n4⟩ := perpendicular (a := 8*x + 6*y) (b := -4*x + 2*y) h4
    (by linarith only [e34])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 8*x + 2*y) (b := 2*y) h5
    (by linarith only [e35])
  let f45 (z₁ w₁ p₁ q₁ : ℝ) := 4*p₁*w₁ + 2*p₁*z₁ + 2*q₁*w₁ - 4*q₁*z₁
  have q45 : f45 (r4*z) (r4*w) (r5*p) (r5*q) = 0 := by
    unfold f45
    linear_combination r4*r5*e45
  rw [m4,n4,m5,n5] at q45
  unfold f45 at q45
  let f345 (z₁ w₁ p₁ q₁ : ℝ) := 8*p₁*w₁*x + 4*p₁*w₁*y - 8*p₁*y*z₁ + 8*q₁*w₁*x - 12*q₁*y*z₁
  have q345 : f345 (r4*z) (r4*w) (r5*p) (r5*q) = 0 := by
    unfold f345
    linear_combination r4*r5*e345
  rw [m4,n4,m5,n5] at q345
  unfold f345 at q345
  have r : (x^2+y^2)^2=0 := by
    linear_combination (1/5*x^2+(29/1280)*x*y+(49/1280)*y^2)*q45 +
      ((1/512)*x+(-1/32)*y)*q345
  exact (sq_pos_of_ne_zero (nonzero_squares h3).ne').ne' r

assert_kernel_only cert012

theorem cert013 {x y z w p q : ℝ}
    (h2 : nontrivial x y)
    (h4 : nontrivial z w)
    (h5 : nontrivial p q)
    (e24 : -2*w*x + 2*w*y + 8*x*z + 8*y*z = 0)
    (e25 : 6*p*x + 2*p*y + 2*q*x - 2*q*y = 0)
    (e45 : 4*p*w + 2*p*z + 2*q*w - 4*q*z = 0)
    (e245 : 22*p*w*x + 10*p*w*y - 12*p*y*z + 10*q*w*x - 6*q*w*y - 24*q*x*z
      - 32*q*y*z = 0) : False := by
  obtain ⟨r4,m4,n4⟩ := perpendicular (a := 8*x + 8*y) (b := -2*x + 2*y) h4
    (by linarith only [e24])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 6*x + 2*y) (b := 2*x - 2*y) h5
    (by linarith only [e25])
  let f45 (z₁ w₁ p₁ q₁ : ℝ) := 4*p₁*w₁ + 2*p₁*z₁ + 2*q₁*w₁ - 4*q₁*z₁
  have q45 : f45 (r4*z) (r4*w) (r5*p) (r5*q) = 0 := by
    unfold f45
    linear_combination r4*r5*e45
  rw [m4,n4,m5,n5] at q45
  unfold f45 at q45
  let f245 (z₁ w₁ p₁ q₁ : ℝ) := 22*p₁*w₁*x + 10*p₁*w₁*y - 12*p₁*y*z₁
      + 10*q₁*w₁*x - 6*q₁*w₁*y - 24*q₁*x*z₁ - 32*q₁*y*z₁
  have q245 : f245 (r4*z) (r4*w) (r5*p) (r5*q) = 0 := by
    unfold f245
    linear_combination r4*r5*e245
  rw [m4,n4,m5,n5] at q245
  unfold f245 at q245
  have r : (x^2+y^2)^2=0 := by
    linear_combination (141/6656*x^2+(127/13312)*x*y+(-457/13312)*y^2)*q45 +
      ((-251/26624)*x+(39/2048)*y)*q245
  exact (sq_pos_of_ne_zero (nonzero_squares h2).ne').ne' r

assert_kernel_only cert013

theorem cert014 {x y z w p q : ℝ}
    (h2 : nontrivial x y)
    (h3 : nontrivial z w)
    (h5 : nontrivial p q)
    (e23 : -3*w*x + 2*w*y + 2*x*z + 12*y*z = 0)
    (e25 : 6*p*x + 8*p*y + 2*q*x = 0)
    (e35 : 6*p*w + 8*p*z + 2*q*w = 0)
    (e235 : 22*p*w*x - 48*p*y*z + 3*q*w*x - 6*q*w*y - 6*q*x*z - 4*q*y*z = 0) : False := by
  obtain ⟨r3,m3,n3⟩ := perpendicular (a := 2*x + 12*y) (b := -3*x + 2*y) h3
    (by linarith only [e23])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 6*x + 8*y) (b := 2*x) h5
    (by linarith only [e25])
  let f35 (z₁ w₁ p₁ q₁ : ℝ) := 6*p₁*w₁ + 8*p₁*z₁ + 2*q₁*w₁
  have q35 : f35 (r3*z) (r3*w) (r5*p) (r5*q) = 0 := by
    unfold f35
    linear_combination r3*r5*e35
  rw [m3,n3,m5,n5] at q35
  unfold f35 at q35
  let f235 (z₁ w₁ p₁ q₁ : ℝ) := 22*p₁*w₁*x - 48*p₁*y*z₁ + 3*q₁*w₁*x - 6*q₁*w₁*y
      - 6*q₁*x*z₁ - 4*q₁*y*z₁
  have q235 : f235 (r3*z) (r3*w) (r5*p) (r5*q) = 0 := by
    unfold f235
    linear_combination r3*r5*e235
  rw [m3,n3,m5,n5] at q235
  unfold f235 at q235
  have r : (x^2+y^2)^2=0 := by
    linear_combination (83/1664*x^2+(-49/8320)*x*y+(109/832)*y^2)*q35 +
      ((-353/16640)*x+(157/3328)*y)*q235
  exact (sq_pos_of_ne_zero (nonzero_squares h2).ne').ne' r

assert_kernel_only cert014

theorem cert024 {x y z w p q : ℝ}
    (h1 : nontrivial x y)
    (h3 : nontrivial z w)
    (h5 : nontrivial p q)
    (e13 : -2*w*x + 2*w*y + 2*x*z + 6*y*z = 0)
    (e15 : 2*p*x - 2*p*y + 2*q*x + 2*q*y = 0)
    (e35 : 6*p*w + 2*p*z + 2*q*w - 2*q*z = 0)
    (e135 : 4*p*w*x - 18*p*w*y - 18*p*y*z + 2*q*w*x + 2*q*x*z + 4*q*y*z = 0) : False := by
  obtain ⟨r3,m3,n3⟩ := perpendicular (a := 2*x + 6*y) (b := -2*x + 2*y) h3
    (by linarith only [e13])
  obtain ⟨r5,m5,n5⟩ := perpendicular (a := 2*x - 2*y) (b := 2*x + 2*y) h5
    (by linarith only [e15])
  let f35 (z₁ w₁ p₁ q₁ : ℝ) := 6*p₁*w₁ + 2*p₁*z₁ + 2*q₁*w₁ - 2*q₁*z₁
  have q35 : f35 (r3*z) (r3*w) (r5*p) (r5*q) = 0 := by
    unfold f35
    linear_combination r3*r5*e35
  rw [m3,n3,m5,n5] at q35
  unfold f35 at q35
  let f135 (z₁ w₁ p₁ q₁ : ℝ) := 4*p₁*w₁*x - 18*p₁*w₁*y - 18*p₁*y*z₁ + 2*q₁*w₁*x
      + 2*q₁*x*z₁ + 4*q₁*y*z₁
  have q135 : f135 (r3*z) (r3*w) (r5*p) (r5*q) = 0 := by
    unfold f135
    linear_combination r3*r5*e135
  rw [m3,n3,m5,n5] at q135
  unfold f135 at q135
  have r : (x^2+y^2)^2=0 := by
    linear_combination (-1/32*x^2+(1/16)*x*y+(3/32)*y^2)*q35 +
      ((0)*x+(1/16)*y)*q135
  exact (sq_pos_of_ne_zero (nonzero_squares h1).ne').ne' r

assert_kernel_only cert024

end
end TetraStereo.Clar.Affinity.Batch
