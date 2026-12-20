module

public import TetraStereo.HollowDescentChain

@[expose] public section

/-! The strict high-dimensional volume bound conditioned only on the
two local tests at ranks three and four, and the projected volume hypotheses.
All high-rank geometric data are constructed from the single input body.
-/

open Set MeasureTheory

namespace Hollow.Integral.Descent
open Diameter

variable {d : ℕ} {P : Set (Space d)}

/-- Above rank three use the plain strict Sylvester thresholds, without rounding. -/
def LargeImages (P : Set (Space d)) : Prop :=
  ∀ i, 4 ≤ i → i < d → ∀ Q : Set (Space i), Image P Q →
    (f 1 i : ℝ) < (i.factorial : ℝ) * volume.real Q

theorem LargeImages.square (large : LargeImages P) {i : ℕ} (hi : 4 ≤ i) (li : i < d)
    {Q : Set (Space i)} (im : Image P Q) :
    (f 1 (i-1) : ℝ)^2 ≤ (i.factorial : ℝ) * volume.real Q := by
  refine le_trans ?_ (large i hi li Q im).le
  have id : f 1 i = f 1 (i-1)*(f 1 (i-1)+1) := by
    exact (congrArg (f 1) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
  rw [id]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (f 1 (i-1))]

theorem high_rank (hd : 5 ≤ d) (hk : IsCompact P) (cv : Convex ℝ P)
    (full : (interior P).Nonempty) (hol : Disjoint (Lattice d) (interior P))
    (large : LargeImages P)
    (base : ∀ Q : Set (Space 3), Image P Q → 43/6 ≤ volume.real Q)
    (three : ∀ Q : Set (Space 3), Image P Q → ∀ L, Body Q L →
      ∀ s : ℝ, 3/5 < s → s ≤ 1 → Available (Lattice 3) Q s →
      Clipped.Levels (s^3*volume.real Q) s (s*L))
    (four : ∀ Q : Set (Space 4), Image P Q → ∀ L, Body Q L →
      Available (Lattice 4) Q (99/100) →
      Clipped.Levels4 (volume.real Q) L (99/100)) :
    (d.factorial : ℝ) * volume.real P < (f 1 (d-1) : ℝ)^2 := by
  obtain ⟨K,J,c⟩ := chain (by omega) hk cv full
  have i3 := c.image 3 le_rfl (by omega)
  have i4 := c.image 4 (by decide) (by omega)
  have y : 75 < volume.real (K 4) := by
    have a := large 4 le_rfl (by omega) _ i4
    norm_num [f,Nat.factorial] at a
    linarith only [a]
  by_contra! e
  refine (c.charts hol).obstruction hd ?_ y (base _ i3)
    (three _ i3 _ (c.body 3 le_rfl (by omega)))
    (four _ i4 _ (c.body 4 (by decide) (by omega)))
  intro i hi li
  rcases eq_or_lt_of_le li with eq | lt
  · subst i
    rw [← c.top] at e
    exact e
  exact large.square (by omega) lt (c.image _ (by omega) li)

end Hollow.Integral.Descent

assert_kernel_only Hollow.Integral.Descent.LargeImages.square
#print axioms Hollow.Integral.Descent.LargeImages.square
assert_kernel_only Hollow.Integral.Descent.high_rank
#print axioms Hollow.Integral.Descent.high_rank
