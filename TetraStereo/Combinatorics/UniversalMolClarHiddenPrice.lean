module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSignal

@[expose] public section

/-! # Sharp exponent for potential Pauli settings under adaptive finite testing -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}

/-- Separate expectations, geometric mean and hard-cap consequences. -/
structure Price (n k : ℕ) (x y : Result) : Prop where
  first : (5/3:ℝ)^n / 24 ≤ x.copies
  second : (5/3:ℝ)^n / 24 ≤ y.copies
  geometric : (1 - Real.sqrt (8/9)) * (5/3:ℝ)^n ≤ geom x.copies y.copies
  average : (1 - Real.sqrt (8/9)) * (5/3:ℝ)^n ≤ (x.copies + y.copies)/2
  cap : (1 - Real.sqrt (8/9)) * (5/3:ℝ)^n ≤ (k:ℝ)
  exact_cap : (1 - (3/5:ℝ)^n)^k ≤ Real.sqrt (8/9)

theorem geom_le {a b : ℝ} (u : 0 ≤ a) (w : 0 ≤ b) : geom a b ≤ (a+b)/2 := by
  unfold geom
  nlinarith only [Real.sq_sqrt u,Real.sq_sqrt w,sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem Plan.price (hv : Quantum.energy (Quantum.vector v) = 1)
    (hw : Quantum.energy (Quantum.vector w) = 1)
    (bound : ∀ W, Permit E m W → rootLoss (seen W v) (seen W w) ≤ 2*(3/5:ℝ)^n)
    (t : Plan E m v w k x y) (s : 2/3 ≤ success x y) : Price n k x y := by
  have a := t.both hv hw bound s
  have c := t.common hv hw (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) bound
  have b := c.limits s
  have d (r z : ℝ) (u : r ≤ (3/5:ℝ)^n * z) : r * (5/3:ℝ)^n ≤ z := by
    have e := mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ (5/3:ℝ)^n by positivity)
    rwa [mul_comm _ z,mul_assoc,←mul_pow,show (3/5:ℝ)*(5/3) = 1 by norm_num,
      one_pow,mul_one] at e
  have g := d _ _ b.2
  have avg := g.trans (geom_le c.left.paid c.right.paid)
  have f : (5/3:ℝ)^n / 24 = (1/24)*(5/3:ℝ)^n := by ring
  exact ⟨f.trans_le (d _ _ a.1),f.trans_le (d _ _ a.2),g,avg,
    avg.trans (by linarith [c.left.budget,c.right.budget]),b.1⟩

theorem Layout.price {J : Type*} [Fintype J] {l : Layout I J n}
    (v : l.Valid E) (pos : 0 < n) (t : Plan E .potential (l.cat false) (l.cat true) k x y)
    (s : 2/3 ≤ success x y) : Price n k x y :=
  t.price (l.energy pos false) (l.energy pos true) (fun _ p => Layout.mode_root v p) s

assert_kernel_only Layout.price

end
end TetraStereo.Clar.Hidden
