module

public import TetraStereo.Combinatorics.UniversalMolClarCensus
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! # Bit sets of bond supports

An ordinary drawing contributes one bit in each row. The union
of two such supports determines the entire doubled drawing,
including multiplicities. The representation does not depend on
which two drawings were used to factor it.
-/
namespace TetraStereo.Clar.Masks
open Columns Equiv Matching
section
variable {n : ℕ} {E : Fin n → Fin n → Prop}
  {i j k l : Fin n} {P Q R S : Perm (Fin n)}

def pos (i j : Fin n) := n*i.val+j.val

theorem pos_lt (h : i.val < k.val) : pos i j < pos k l := by
  have e := Nat.mul_le_mul_left n (show i.val+1 ≤ k.val from h)
  rw [Nat.mul_succ] at e
  unfold pos
  omega

theorem pos_inj : pos i j = pos k l ↔ i = k ∧ j = l := by
  constructor
  · intro e
    have h : i = k := by
      rcases lt_trichotomy i.val k.val with a|a|a
      · exact ((pos_lt a).ne e).elim
      · exact Fin.ext a
      exact ((pos_lt a).ne e.symm).elim
    subst k
    exact ⟨rfl,Fin.ext (Nat.add_left_cancel e)⟩
  · rintro ⟨rfl,rfl⟩;rfl

def part (f : Fin n → Fin n) : List (Fin n) → ℕ
  | [] => 0
  | r::rs => 2 ^ pos r (f r) ||| part f rs

def encode (f : Fin n → Fin n) := part f (List.finRange n)

theorem part_spec (f : Fin n → Fin n) (L : List (Fin n)) (x : ℕ) :
    (part f L).testBit x = true ↔ ∃ i ∈ L, pos i (f i) = x := by
  induction L with
  | nil => simp [part]
  | cons a l ih => simp [part,Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem spec (f : Fin n → Fin n) (x : ℕ) :
    (encode f).testBit x = true ↔ ∃ i, pos i (f i) = x := by
  simp [encode,part_spec]

theorem bit (f : Fin n → Fin n) (i j : Fin n) :
    (encode f).testBit (pos i j) = true ↔ f i = j := by simp [spec,pos_inj]

def both (P Q : Perm (Fin n)) := encode P ||| encode Q

theorem both_bit (P Q : Perm (Fin n)) (i j : Fin n) :
    (both P Q).testBit (pos i j) = true ↔ P i = j ∨ Q i = j := by
  simp only [both,Nat.testBit_or,Bool.or_eq_true,bit]


theorem both_eq : both P Q = both R S ↔ code P Q = code R S := by
  constructor
  · intro e
    have h (i j) : P i = j ∨ Q i = j ↔ R i = j ∨ S i = j := by
      rw [← both_bit,← both_bit,e]
    funext i
    apply Sym2.eq_iff.mpr
    have a := (h i (P i)).mp (.inl rfl)
    have b := (h i (Q i)).mp (.inr rfl)
    have c := (h i (R i)).mpr (.inl rfl)
    have d := (h i (S i)).mpr (.inr rfl)
    grind
  · intro e
    apply Nat.eq_of_testBit_eq
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [both,Nat.testBit_or,Bool.or_eq_true,spec,← exists_or]
    apply exists_congr
    intro i
    rcases Sym2.eq_iff.mp (show s(P i,Q i) = s(R i,S i) from congrFun e i) with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]
    · rw [u,v,or_comm]

noncomputable def key (d : Double E) := both (pair d).1 (pair d).2

theorem key_eq {d : Double E} : key d = both P Q ↔ d.val = code P Q := by
  have h : code (pair d).1 (pair d).2 = d.val := d.property.choose_spec.2.2
  rw [key,both_eq,h]

theorem key_inj : Function.Injective (key (E := E)) := by
  intro d e h
  exact Subtype.ext (key_eq.mp h |>.trans e.property.choose_spec.2.2)

assert_kernel_only key_inj

end
end TetraStereo.Clar.Masks
