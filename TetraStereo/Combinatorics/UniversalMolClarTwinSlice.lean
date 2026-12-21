module

public import TetraStereo.Combinatorics.UniversalMolClarTwinFront

@[expose] public section

/-! # Margins and saturation at a corner -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E}

theorem two_changed {f g : I → ℕ} (h : ∑ i, f i = ∑ i, g i)
    (ne : a ≠ b) (off : ∀ i, f i ≠ g i → i = a ∨ i = b) :
    f a + f b = g a + g b := by
  have mem : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm ne,mem_univ b⟩
  have same : ∑ i ∈ (univ.erase a).erase b, f i = ∑ i ∈ (univ.erase a).erase b, g i := by
    refine sum_congr rfl fun i hi => by_contra fun bad => ?_
    rcases off i bad with k|k
    · exact (mem_erase.mp (mem_erase.mp hi).2).1 k
    exact (mem_erase.mp hi).1 k
  rw [← add_sum_erase _ f (mem_univ a),← add_sum_erase _ g (mem_univ a),
    ← add_sum_erase _ f mem,← add_sum_erase _ g mem,same] at h
  omega

theorem Front.row_join (k : Front c S v u a b) (hd : d ∈ S) (he : e ∈ S) :
    count d v a + count d v b = count e v a + count e v b :=
  two_changed (balanced.row d e v) k.ab fun j t => k.row j ⟨d,hd,e,he,t⟩

theorem Front.col_join (k : Front c S v u a b) (hd : d ∈ S) (he : e ∈ S) :
    count d v b + count d u b = count e v b + count e u b :=
  two_changed (balanced.col d e b) k.vu fun i t => k.col i ⟨d,hd,e,he,t⟩

theorem Front.fixed_row (k : Front c S v u a b) (hd : d ∈ S) (he : e ∈ S)
    (h : count d v b = count e v b) (j) : count d v j = count e v j := by
  by_contra bad
  rcases k.row j ⟨d,hd,e,he,bad⟩ with rfl|rfl
  · have eq := k.row_join hd he
    omega
  exact bad h

theorem Front.fixed_col (k : Front c S v u a b) (hd : d ∈ S) (he : e ∈ S)
    (h : count d v b = count e v b) (i) : count d i b = count e i b := by
  by_contra bad
  rcases k.col i ⟨d,hd,e,he,bad⟩ with rfl|rfl
  · exact bad h
  have eq := k.col_join hd he
  omega

theorem two_le {f : I → ℕ} (h : ∑ i, f i = 2) (ne : a ≠ b) : f a + f b ≤ 2 := by
  have mem : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm ne,mem_univ b⟩
  rw [← add_sum_erase _ f (mem_univ a),← add_sum_erase _ f mem] at h
  omega

theorem row_sat (h : count d v a = 2) (j) (ne : j ≠ a) : count d v j = 0 := by
  have := two_le (row_sum d v) ne
  omega

theorem col_sat (h : count d v a = 2) (i) (ne : i ≠ v) : count d i a = 0 := by
  have := two_le (col_sum d a) ne
  omega

assert_kernel_only Front.row_join
assert_kernel_only Front.col_join
end
end TetraStereo.Clar.Twin
