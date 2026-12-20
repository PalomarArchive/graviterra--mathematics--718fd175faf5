module

public import TetraStereo.KernelOnly
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Prime cyclic slices of a grid.  The sum of j copies of the slice
misses zero, so its size is at most 1 + (p−2)/j. A short translation
proof is included to keep the dependency selection small. -/
namespace Hollow.Diameter
open Finset
variable {p : ℕ} [Fact p.Prime]

private theorem exits (A : Finset (ZMod p)) (ha : A.Nonempty)
    (h : ∃ z, z ∉ A) (d : ZMod p) (hd : d ≠ 0) :
    ∃ a ∈ A, a + d ∉ A := by
  by_contra! closed
  obtain ⟨x,hx⟩ := ha
  obtain ⟨z,hz⟩ := h
  have all (m : ℕ) : x + m * d ∈ A := by
    induction m with
    | zero => simpa using hx
    | succ m ih => simpa [Nat.cast_add,add_mul,add_assoc] using closed _ ih
  have key := all ((z-x)/d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_sub_cancel] at key
  exact hz key

theorem sum_growth (A B C : Finset (ZMod p)) (ha : A.Nonempty)
    (hb : B.Nonempty) (miss : ∃ z, z ∉ C)
    (sub : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) :
    A.card + B.card ≤ C.card + 1 := by
  obtain ⟨y,hy⟩ := hb
  by_cases small : ∀ z ∈ B, z = y
  · have eq : B = {y} := by
      ext z
      exact ⟨fun hz => mem_singleton.mpr (small z hz),fun hz => mem_singleton.mp hz ▸ hy⟩
    rw [eq,card_singleton]
    exact Nat.add_le_add_right (card_le_card_of_injOn (· + y)
      (fun x hx => sub x hx y hy) (add_left_injective y).injOn) 1
  push Not at small
  obtain ⟨z,hz,ne⟩ := small
  obtain ⟨a,haa,no⟩ := exits A ha (by
    obtain ⟨c,hc⟩ := miss
    exact ⟨c-y,fun h => hc (by simpa using sub _ h y hy)⟩) (z-y) (sub_ne_zero.mpr ne)
  let f := fun t : ZMod p => (a-y)+t
  let V := B.filter fun t => f t ∈ A
  let U := A ∪ B.image f
  have yv : y ∈ V := mem_filter.mpr ⟨hy,by simpa [f] using haa⟩
  have lt : V.card < B.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => no ?_⟩
    have zn := (mem_filter.mp (h hz)).2
    simpa [f,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using zn
  have sub' : ∀ x ∈ U, ∀ t ∈ V, x + t ∈ C := by
    intro x hx t ht
    obtain ⟨bt,at'⟩ := mem_filter.mp ht
    rcases mem_union.mp hx with h | h
    · exact sub _ h _ bt
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      simpa [f,add_assoc,add_comm,add_left_comm] using sub _ at' _ hr
  have eq : A ∩ B.image f = V.image f := by
    ext x
    simp only [V,mem_inter,mem_image,mem_filter]
    constructor
    · rintro ⟨hx,t,ht,rfl⟩
      exact ⟨t,⟨ht,hx⟩,rfl⟩
    · rintro ⟨t,⟨ht,hx⟩,rfl⟩
      exact ⟨hx,t,ht,rfl⟩
  have cnt := card_union_add_card_inter A (B.image f)
  have inj : Function.Injective f := add_right_injective _
  rw [eq,card_image_of_injective _ inj,card_image_of_injective _ inj] at cnt
  have step := sum_growth U V C (ha.mono subset_union_left) ⟨y,yv⟩ miss sub'
  rwa [← cnt]
termination_by B.card

theorem repeated (S : ℕ → Finset (ZMod p))
    (add : ∀ i, 0 < i → ∀ a ∈ S i, ∀ b ∈ S 1, a+b ∈ S (i+1))
    (j : ℕ) (hj : 0 < j) (miss : ∃ c, c ∉ S j) :
    j * (S 1).card ≤ (S j).card + (j-1) := by
  by_cases empty : S 1 = ∅
  · simp [empty]
  have h1 := Finset.ne_empty_iff_nonempty.mp empty
  have sn (i : ℕ) (hi : 0 < i) : (S i).Nonempty := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases iz : i = 0
      · subst i; exact h1
      obtain ⟨a,ha⟩ := ih (by omega)
      obtain ⟨b,hb⟩ := h1
      exact ⟨_,add _ (by omega) _ ha _ hb⟩
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases jz : j = 0
    · subst j; simp
    have hp : 0 < j := by omega
    have cur := sum_growth _ _ _ (sn j hp) h1 miss (add j hp)
    obtain ⟨c,hc⟩ := miss
    obtain ⟨b,hb⟩ := h1
    have prev := ih hp ⟨c-b, fun h => hc (by simpa using add j hp (c-b) h b hb)⟩
    rw [Nat.succ_mul]
    omega

variable {d : ℕ}
def line (U : Finset (Fin d → ZMod p)) (v : Fin d → ZMod p) : Finset (ZMod p) :=
  univ.filter fun a => a • v ∈ U

theorem average (U : Finset (Fin d → ZMod p)) (j : ℕ)
    (h : ∀ v, j * (line U v).card ≤ p+j) :
    j * ((p-1) * U.card) ≤ p^d * (p+j) := by
  let f := fun (a : ZMod p) (v : Fin d → ZMod p) => if a • v ∈ U then 1 else (0:ℕ)
  have col (a : ZMod p) (ha : a ∈ univ.erase (0 : ZMod p)) :
      U.card ≤ ∑ v, f a v := by
    have hn := (mem_erase.mp ha).1
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine card_le_card_of_injOn (fun x => a⁻¹ • x) (fun x hx => ?_) ?_
    · exact mem_filter.mpr ⟨mem_univ _,by rwa [smul_inv_smul₀ hn]⟩
    intro x _ y _ he
    simpa [smul_inv_smul₀ hn] using congrArg (a • ·) he
  have count : (p-1)*U.card ≤ ∑ v, (line U v).card := by
    calc
      _ = ∑ _a ∈ univ.erase (0:ZMod p), U.card := by
        simp [card_erase_of_mem (mem_univ (0:ZMod p)),ZMod.card]
      _ ≤ ∑ a ∈ univ.erase (0:ZMod p), ∑ v, f a v := sum_le_sum col
      _ ≤ ∑ a, ∑ v, f a v := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by
        rw [sum_comm]
        simp only [f,line,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  refine (Nat.mul_le_mul_left j count).trans ?_
  rw [mul_sum]
  have key := sum_le_sum (s := univ) (fun v _ => h v)
  simpa [Fintype.card_fun,ZMod.card] using key

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.sum_growth
assert_kernel_only Hollow.Diameter.repeated
assert_kernel_only Hollow.Diameter.average
#print axioms Hollow.Diameter.average
