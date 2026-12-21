module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityProfile

@[expose] public section

/-! # The exceptional Pauli coloring and the binary balance law -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

private def six (a b c x y z : Tri) : ℕ := agree a x + agree b y + agree c z

private theorem colors (a b c x y z : Tri) :
    (a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧ x ≠ 2 ∧ y ≠ 2 ∧ z ≠ 2 →
      six a b c x y z ≤ six a b c y z x + 2 ∧ six a b c y z x ≤ six a b c x y z + 2) ∧
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ a ≠ z ∧ b ≠ x ∧ c ≠ y →
      (six a b c x y z = 3 ∧ six a b c y z x = 0) ∨
      (six a b c y z x = 3 ∧ six a b c x y z = 0)) := by
  revert b c x y z
  fin_cases a <;> decide +kernel

private theorem ordinary (C : Site → Tri) : hits C false =
    six (C (.inr 0)) (C (.inr 1)) (C (.inr 2)) (C (.inl 0)) (C (.inl 1)) (C (.inl 2)) := by
  rw [hits,Fin.sum_univ_three]
  rfl

private theorem alternate (C : Site → Tri) : hits C true =
    six (C (.inr 0)) (C (.inr 1)) (C (.inr 2)) (C (.inl 1)) (C (.inl 2)) (C (.inl 0)) := by
  rw [hits,Fin.sum_univ_three]
  rfl

theorem hits_close (h : ∀ i, C i ≠ 2) (s t : Bool) :
    hits C s ≤ hits C t + 2 := by
  have v := (colors _ _ _ _ _ _).1 ⟨h (.inr 0),h (.inr 1),h (.inr 2),
    h (.inl 0),h (.inl 1),h (.inl 2)⟩
  rw [←ordinary,←alternate] at v
  cases s <;> cases t <;> omega

theorem either_pattern (C : Site → Tri) :
    (∃ i j, i ≠ j ∧ adjacent i j = false ∧ C i = C j) ∨
    (∃ s, hits C s = 3 ∧ hits C (!s) = 0) := by
  by_cases h : ∃ i j, i ≠ j ∧ adjacent i j = false ∧ C i = C j
  · exact .inl h
  right
  have u (i j) (n : i ≠ j) (a : adjacent i j = false) : C i ≠ C j :=
    fun e => h ⟨i,j,n,a,e⟩
  have v := (colors _ _ _ _ _ _).2 ⟨
    u (.inr 0) (.inr 1) (by decide) rfl, u (.inr 0) (.inr 2) (by decide) rfl,
    u (.inr 1) (.inr 2) (by decide) rfl, u (.inl 0) (.inl 1) (by decide) rfl,
    u (.inl 0) (.inl 2) (by decide) rfl, u (.inl 1) (.inl 2) (by decide) rfl,
    u (.inr 0) (.inl 2) (by decide) rfl, u (.inr 1) (.inl 0) (by decide) rfl,
    u (.inr 2) (.inl 1) (by decide) rfl⟩
  rw [←ordinary,←alternate] at v
  exact v.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

theorem flat (p : Palette F C) {s : Bool} (h : hits C s = 0) (z : Site → Bool) :
    Complex.normSq (term F s z) = 1/8 := by
  have e (i : Tri) : C (.inr i) ≠ C (.inl (step s i)) := by
    intro a
    have d : agree (C (.inr i)) (C (.inl (step s i))) ≤ hits C s :=
      single_le_sum (f := fun k => agree (C (.inr k)) (C (.inl (step s k))))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [h,agree,a] at d
  rw [term_links,map_prod]
  simp only [fun i => link_other (p.pin _ (z (.inr i))) (p.pin _ (z (.inl (step s i)))) (e i),
    prod_const,card_univ]
  norm_num [Tri]

assert_kernel_only either_pattern
assert_kernel_only hits_close

end
end TetraStereo.Clar.Affinity
