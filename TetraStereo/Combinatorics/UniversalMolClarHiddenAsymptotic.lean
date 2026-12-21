module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenFrontier
public import TetraStereo.Combinatorics.UniversalMolClarHiddenRatesExact

@[expose] public section

/-! # The sharp square-root prefactor and exponential base for both unrestricted Pauli classes -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {m : Mode}
  {n k : ℕ} {x y : Result} {v w : Bits I → ℂ}
  {W D : Bits I → Product.Row (Sites I)} {r : Bool}

/-- The constants on either side of this scale depend only on the Pauli alphabet. -/
def costScale (r : Bool) (n : ℕ) := Real.sqrt ((n:ℝ)+1) / decayRate r ^ n

def lowerCost (r : Bool) := (1/24) / upperRate r

def upperCost (r : Bool) := (1/2) / (capture r * lowerRate r)

theorem capture_pos (r : Bool) : 0 < capture r := by cases r <;> norm_num [capture]

theorem cost_positive (r : Bool) (n : ℕ) :
    0 < lowerCost r ∧ 0 < upperCost r ∧ 0 < costScale r n := by
  obtain ⟨a,_,b,c⟩ := rate_constants r
  exact ⟨div_pos (by norm_num) c,div_pos (by norm_num) (mul_pos (capture_pos r) b),
    div_pos (Bin.width_pos n) (pow_pos a n)⟩

private theorem count_le {x : ℝ} (a : 0 ≤ x) (h : 1/24 ≤ branchMass r n * x) :
    lowerCost r * costScale r n ≤ x := by
  obtain ⟨d,_,_,u⟩ := rate_constants r
  rw [lowerCost,costScale,div_mul_div_comm,div_le_iff₀ (mul_pos u (pow_pos d n))]
  have g := mul_le_mul_of_nonneg_right (branch_mass_bounds r n).2 a
  have t := mul_le_mul_of_nonneg_right h (Bin.width_pos n).le
  unfold Bin.width at g t
  linarith only [g,t]

private theorem count_ge (h : upperCost r * costScale r n ≤ (k:ℝ)) :
    1/2 ≤ k * (capture r * branchMass r n) := by
  obtain ⟨d,_,a,_⟩ := rate_constants r
  have c := capture_pos r
  rw [upperCost,costScale,div_mul_div_comm,div_le_iff₀
    (mul_pos (mul_pos c a) (pow_pos d n))] at h
  apply (mul_le_mul_iff_left₀ (Bin.width_pos n)).mp
  have g := mul_le_mul_of_nonneg_left (branch_mass_bounds r n).1
    (show 0 ≤ k * capture r by positivity)
  unfold Bin.width at g ⊢
  linarith only [g,h]

theorem Sharp.require_scale (e : Sharp E n v w)
    (p : Plan E (paletteMode r) v w k x y) (s : 2/3 ≤ success x y) :
    lowerCost r * costScale r n ≤ x.copies ∧
    lowerCost r * costScale r n ≤ y.copies ∧
    lowerCost r * costScale r n ≤ (k:ℝ) := by
  have g := e.necessary p s
  have t := e.protocol p.test
  have u := count_le t.left.paid g.first
  exact ⟨u,count_le t.right.paid g.second,u.trans t.left.budget⟩

theorem Sharp.reach_scale (e : Sharp E n v w) (r : Bool) :
    ∃ W, Permit E (paletteMode r) W ∧
      ∀ k : ℕ, upperCost r * costScale r n ≤ (k:ℝ) → Enough W v w k := by
  obtain ⟨W,p,t⟩ := e.suffices r
  exact ⟨W,p,fun _ h => t _ (count_ge h)⟩

/-- A simultaneous finite-sample characterization with fixed constants,
valid independently of graph size and of the number of marked hexagons. -/
theorem Frontier.scale (e : Frontier E n v w) (r : Bool) :
    (0 < lowerCost r ∧ 0 < upperCost r ∧ 0 < costScale r n) ∧
    (∀ k x y, Plan E (paletteMode r) v w k x y → 2/3 ≤ success x y →
      lowerCost r * costScale r n ≤ x.copies ∧ lowerCost r * costScale r n ≤ y.copies ∧
      lowerCost r * costScale r n ≤ (k:ℝ)) ∧
    ∃ W, Permit E (paletteMode r) W ∧
      ∀ k : ℕ, upperCost r * costScale r n ≤ (k:ℝ) → Enough W v w k :=
  ⟨cost_positive r n,fun _ _ _ p s => e.require_scale p s,e.reach_scale r⟩

assert_kernel_only Sharp.require_scale
assert_kernel_only Sharp.reach_scale
assert_kernel_only Frontier.scale

end
end TetraStereo.Clar.Hidden
