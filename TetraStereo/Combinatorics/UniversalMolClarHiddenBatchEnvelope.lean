module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenBatchResidue

@[expose] public section

/-! # Removing feedback from other tiles by local transcript maximization -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n : ℕ} (l : Layout I J n)
  {r : Plan (Sites I) Z}

omit [Fintype J] in
theorem Layout.envelope (h : r.Valid) (k : Fin n) :
    ∃ q : (Site → Z) → ℝ, (∀ y, 0 ≤ q y) ∧ (∑ y, q y ≤ threshold) ∧
      ∀ y t, front r.pad ((l.groups r.early).1 k) ((l.groups (r.next t)).1 k) y ≤ q y := by
  let m (y : Site → Z) (t : Sites I → Z) :=
    front r.pad ((l.groups r.early).1 k) ((l.groups (r.next t)).1 k) y
  have ex (y) : ∃ t, ∀ w, m y w ≤ m y t := by
    obtain ⟨t,_,e⟩ := exists_max_image univ (m y) ⟨fun _ => r.pad, mem_univ _⟩
    exact ⟨t,fun w => e w (mem_univ _)⟩
  choose t e using ex
  let s : Plan Site Z :=
    ⟨r.pad,(l.groups r.early).1 k,(l.groups r.initial).1 k,
      fun y => (l.groups (r.next (t y))).1 k⟩
  have v : s.Valid := ⟨l.head_frame h.base k,fun y => l.head_frame (h.frame (t y)) k,
    fun y i a => h.keep (t y) (l.sites (.inl (k,i))) a⟩
  exact ⟨fun y => m y (t y),fun _ => front_ge _ _ _ _,v.front_bound,e⟩

theorem Layout.envelope_bound (h : r.Valid) :
    (∑ y, (∏ k, front r.pad ((l.groups r.early).1 k)
        ((l.groups (r.next y)).1 k) ((l.groups y).1 k)) *
      (∏ j, rear r.pad ((l.groups r.early).2 j)
        ((l.groups (r.next y)).2 j) ((l.groups y).2 j))) ≤ threshold ^ n := by
  choose q hq b e using l.envelope h
  let U j := rear r.pad ((l.groups r.early).2 j) ((l.groups r.initial).2 j)
  have u (j) : ∑ y, U j y = 1 := rear_total _ _ (l.tail_frame h.base j)
  apply le_trans _ (le_trans (l.total q U).le _)
  · refine sum_le_sum fun y _ => ?_
    simp only [l.tail_eq h]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => front_ge _ _ _ _) (fun k _ => e k _ y))
      (prod_nonneg fun _ _ => rear_ge _ _ _ _)
  simp only [u,prod_const_one,mul_one]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun k _ => sum_nonneg (fun y _ => hq k y)) (fun k _ => b k)

assert_kernel_only Layout.envelope
assert_kernel_only Layout.envelope_bound

end
end TetraStereo.Clar.Hidden
