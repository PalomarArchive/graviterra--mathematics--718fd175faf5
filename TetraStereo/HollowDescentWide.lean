module

public import TetraStereo.HollowDescent
public import TetraStereo.HollowClippedLevels

@[expose] public section

/-!
# The integral wide projection law with two rank-four tests

This variant uses actual available hollow scales and assumes supporting
line data only in dimensions three and four. At rank four the one test
is at 1 when the top dimension is four, and at 99/100 otherwise.
The conclusion is a small image in the sense of Hollow.Data.
-/

namespace Hollow.Integral.Descent

/-- Both rank-three inequalities follow from a single clipped support
integral. The witness need only be bounded by the estimated diameter. -/
theorem three_of_levels {W s R : ℝ} (h : Clipped.Levels W s R)
    (sl : 3/5 < s) (su : s ≤ 1) : ∃ j, j ≤ R ∧ Three W s j := by
  obtain ⟨j,jr,reflect,plane,line⟩ := (h.slice sl).data
  have low : s ≤ j*(s-3/5) → 5/2 ≤ j := by
    intro p
    by_contra! e
    linarith only [p,su,mul_lt_mul_of_pos_right e (sub_pos.mpr sl)]
  refine ⟨j,jr,reflect,plane,?_,?_⟩
  · intro _ p
    obtain ⟨c,nc,up,_,v⟩ := line p
    linarith only [v,Clipped.linear_cap (low p) nc up]
  intro p
  obtain ⟨c,nc,up,g,v⟩ := line p
  have d : 0 < j-1 := by linarith only [low p]
  have rn : 0 ≤ 1+c-c*j := by linarith only [(le_div_iff₀ d).mp up]
  refine ⟨c,nc,up,pow_le_pow_left₀ (by linarith only [sl]) (by linarith only [g]) 2,?_⟩
  unfold Clipped.F at v
  linarith only [pow_nonneg rn 3,mul_le_mul_of_nonneg_left v nc]

/-- Geometric inputs to the unit-spacing wide branch. The predicate H
expresses existence of hollow translates. Only the projected volumes
at ranks two and three require an integrality jump. -/
structure Flag (X : Data) (V J : ℕ → ℝ) (H : ℕ → ℝ → Prop) : Prop where
  projections : Projections X.d V J H
  whole : (X.mass X.d : ℝ) = (X.d.factorial : ℝ)*V X.d
  image : ∀ i, 2 ≤ i → i < X.d → (X.mass i : ℝ) ≤ (i.factorial : ℝ)*V i
  grid : ∀ i, 2 ≤ i → i ≤ 3 → i < X.d → ∃ k : ℕ, X.mass i = k
  planar : X.d = 2 → X.mass 1 < 3
  three : 3 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 →
    ∀ s : ℝ, 3/5 < s → s ≤ 1 → H 3 s → Clipped.Levels (s^3*V 3) s (s*J 3)
  four : 4 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 → 43 ≤ X.mass 3 →
    ∀ m : ℝ, (X.d = 4 ∧ m = 1) ∨ (4 < X.d ∧ m = 99/100) →
    H 4 m → Clipped.Levels4 (V 4) (J 4) m

namespace Flag

variable {X : Data} {V J : ℕ → ℝ} {H : ℕ → ℝ → Prop} (h : Flag X V J H)
include h

theorem jump {i : ℕ} (u : X.u = 1) (hi : 2 ≤ i) (ub : i ≤ 3)
    (li : i < X.d) (fail : ¬ X.small i) :
    ((f 1 i + 1 : ℕ) : ℚ) ≤ X.mass i := by
  obtain ⟨k,hk⟩ := h.grid i hi ub li
  unfold Data.small at fail
  rw [u,hk] at fail
  have gt : f 1 i < k := by exact_mod_cast lt_of_not_ge fail
  rw [hk]
  exact_mod_cast Nat.succ_le_of_lt gt

theorem top (u : X.u = 1) (big : X.large) :
    (f 1 (X.d-1) : ℝ)^2 ≤ (X.d.factorial : ℝ)*V X.d := by
  rw [← h.whole]
  unfold Data.large Data.target at big
  rw [u] at big
  exact_mod_cast big

theorem projected {i : ℕ} (u : X.u = 1) (hi : 2 ≤ i) (li : i < X.d)
    (fail : ¬ X.small i) : (f 1 i : ℝ) < (i.factorial : ℝ)*V i := by
  unfold Data.small at fail
  rw [u] at fail
  exact lt_of_lt_of_le (by exact_mod_cast lt_of_not_ge fail) (h.image i hi li)

theorem large_flag (u : X.u = 1) (big : X.large)
    (fail : ∀ i, 2 ≤ i → i < X.d → ¬ X.small i) : Large X.d V := by
  intro i hi le
  rcases eq_or_lt_of_le le with e | l
  · rw [e]; exact h.top u big
  refine le_trans ?_ (h.projected u (by omega) l (fail _ (by omega) l)).le
  have id : f 1 i = f 1 (i-1)*(f 1 (i-1)+1) := by
    exact (congrArg (f 1) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
  rw [id]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (f 1 (i-1))]

theorem wide (u : X.u = 1) (dim : 2 ≤ X.d) (big : X.large) (wide : ¬ X.narrow) :
    ∃ i, 2 ≤ i ∧ i < X.d ∧ X.small i := by
  by_contra! fail
  unfold Data.narrow at wide
  rw [u] at wide
  norm_num at wide
  have ht := h.top u big
  have hd : 3 ≤ X.d := by
    by_contra! e
    exact (h.planar (by omega)).not_ge wide
  have p : 7 ≤ X.mass 2 := by
    have z := h.jump u (by decide) (by decide) hd (fail 2 le_rfl hd)
    norm_num [f] at z
    exact z
  have q := h.three hd wide p
  have m := h.projections.hollow
  rcases eq_or_lt_of_le hd with e | h4
  · rw [← e] at m ht
    have z := ((q 1 (by norm_num) le_rfl m).slice (by norm_num)).coarse (by norm_num) le_rfl
    rw [one_pow,one_mul] at z
    norm_num [f,Nat.factorial] at ht
    linarith only [ht,rank_three _ z]
  have r : 43 ≤ X.mass 3 := by
    have z := h.jump u (by decide) (by decide) h4 (fail 3 (by decide) h4)
    norm_num [f] at z
    exact z
  have t := h.four h4 wide p r
  have jp := h.projections.pos 4 le_rfl h4
  rcases eq_or_lt_of_le (show 4 ≤ X.d from h4) with e | h5
  · rw [← e] at m ht
    have z := Clipped.four ((t 1 (Or.inl ⟨e.symm,rfl⟩) m).at_scale.final jp (by norm_num))
    rw [one_pow,one_mul] at z
    norm_num [f,Nat.factorial] at ht
    linarith only [ht,z]
  have y : 75 < V 4 := by
    have z := h.projected u (by decide) h5 (fail 4 (by decide) h5)
    norm_num [f,Nat.factorial] at z
    linarith only [z]
  have base : 43/6 ≤ V 3 := by
    have z := h.image 3 (by decide) h4
    norm_num [Nat.factorial] at z
    have r' : (43:ℝ) ≤ X.mass 3 := by exact_mod_cast r
    linarith only [z,r']
  apply h.projections.impossible (h.large_flag u big fail) h5 y base
  · exact fun s sl su hs => three_of_levels (q s sl su hs) sl su
  intro hh
  exact Clipped.four ((t _ (Or.inr ⟨h5,rfl⟩) hh).at_scale.final jp le_rfl)

/-- Direct strict inequality for the remaining unit-spacing case. -/
theorem strict (u : X.u = 1) (dim : 2 ≤ X.d) (wide : ¬ X.narrow)
    (large : ∀ i, 2 ≤ i → i < X.d → ¬ X.small i) :
    (X.d.factorial : ℝ) * V X.d < (f 1 (X.d-1) : ℝ)^2 := by
  rw [← h.whole]
  have lt : X.mass X.d < X.target := by
    by_contra! e
    obtain ⟨i,hi,li,s⟩ := h.wide u dim e wide
    exact large i hi li s
  unfold Data.target at lt
  rw [u] at lt
  exact_mod_cast lt

end Flag
end Hollow.Integral.Descent
assert_kernel_only Hollow.Integral.Descent.three_of_levels
#print axioms Hollow.Integral.Descent.three_of_levels
assert_kernel_only Hollow.Integral.Descent.Flag.jump
#print axioms Hollow.Integral.Descent.Flag.jump
assert_kernel_only Hollow.Integral.Descent.Flag.top
#print axioms Hollow.Integral.Descent.Flag.top
assert_kernel_only Hollow.Integral.Descent.Flag.projected
#print axioms Hollow.Integral.Descent.Flag.projected
assert_kernel_only Hollow.Integral.Descent.Flag.large_flag
#print axioms Hollow.Integral.Descent.Flag.large_flag
assert_kernel_only Hollow.Integral.Descent.Flag.wide
#print axioms Hollow.Integral.Descent.Flag.wide
assert_kernel_only Hollow.Integral.Descent.Flag.strict
#print axioms Hollow.Integral.Descent.Flag.strict
