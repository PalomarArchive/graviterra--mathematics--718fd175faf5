module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenProper

@[expose] public section

/-! # An alternating six-cycle must contain a vertical edge -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop} {l : Layout I J n}

private theorem change_height {r a b : Point} (u : Neighbor a r) (v : Neighbor b r)
    (n : a ≠ b) (h : a.2 = b.2) : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
  have e : a.1 ≠ b.1 := fun k => n (Prod.ext k h)
  unfold Neighbor at u v
  omega

theorem Layout.rise (v : l.Valid E) (c : Chart E) (k : Fin n) :
    ∃ i : Tri, (c.L (l.L (.inl (k,i)))).2 ≠ (c.L (l.L (.inl (k,turn i)))).2 := by
  by_contra! e
  let x (i : Tri) := (c.L (l.L (.inl (k,i)))).1
  have m (i : Tri) : x i + 1 = x (turn i) ∨ x (turn i) + 1 = x i := by
    apply change_height (c.near _ _ (Layout.opposite v k i false))
      (c.near _ _ (Layout.opposite v k i true)) _ (e i)
    intro z
    have h : i = turn i := congrArg Prod.snd (Sum.inl.inj (l.L.injective (c.li z)))
    exact (show ∀ i, i ≠ turn i by decide +kernel) i h
  have a : x 0 + 1 = x 1 ∨ x 1 + 1 = x 0 := m 0
  have b : x 1 + 1 = x 2 ∨ x 2 + 1 = x 1 := m 1
  have d : x 2 + 1 = x 0 ∨ x 0 + 1 = x 2 := m 2
  omega

theorem Layout.positive (v : l.Valid E) (c : Chart E) (k : Fin n) :
    0 < hits ((l.groups (XYZ.shade c)).1 k) false := by
  by_contra! e
  let C := (l.groups (XYZ.shade c)).1 k
  have d : hits C false = hits C true := Layout.balance v (painted c) k
  have z (s : Bool) : hits C s = 0 := by
    have h : hits C false ≤ 0 := e
    cases s <;> omega
  have m (i : Tri) (s : Bool) :
      (c.L (l.L (.inl (k,step s i)))).2 = (c.R (l.R (.inl (k,i)))).2 := by
    have u : agree (C (.inr i)) (C (.inl (step s i))) ≤ hits C s :=
      single_le_sum (f := fun j => agree (C (.inr j)) (C (.inl (step s j))))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have a := Layout.opposite v k i s
    have n : c.L (l.L (.inl (k,step s i))) ≠ Hex.north (c.R (l.R (.inl (k,i)))) := by
      intro r
      have s' : C (.inr i) = C (.inl (step s i)) := (XYZ.colors a).mpr r
      simp [z,agree,s'] at u
    rcases Hex.around (c.near _ _ a) with h|h|h
    · rw [h]
    · rw [h];rfl
    exact (n h).elim
  obtain ⟨i,h⟩ := Layout.rise v c k
  exact h ((m i false).trans (m i true).symm)

assert_kernel_only Layout.rise
assert_kernel_only Layout.positive

end
end TetraStereo.Clar.Hidden
