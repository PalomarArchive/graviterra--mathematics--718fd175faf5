module

public import TetraStereo.Combinatorics.UniversalMolClarMasks

@[expose] public section

/-! # When an integer represents a genuine measurement

The bit at position ni+j records disagreement between right
site i and left site j. Recover colors relative to right site
zero. The certificate checks that every disagreement bit is
then reproduced, even for positions with no bond.
-/
namespace TetraStereo.Clar.Masks
open Columns Equiv Matching
section
variable {n : ℕ} {E : Fin n → Fin n → Prop}
  {v : ℕ} {P Q : Perm (Fin n)}

def colors (n v : ℕ) : Bits (Fin n) :=
  Sum.elim (fun j => v.testBit j.val)
    (fun i => v.testBit (n*i.val) != v.testBit 0)

def isRow (n v : ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (v.testBit (pos i j) == false) == (colors n v (.inl j) == colors n v (.inr i))

theorem isRow_spec (h : isRow n v = true) (i j : Fin n) :
    v.testBit (pos i j) = false ↔ colors n v (.inl j) = colors n v (.inr i) := by
  simp only [isRow,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq] at h
  simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp (h i j)

theorem fits_iff (h : isRow n v = true) (P : Perm (Fin n)) :
    fits P (colors n v) ↔ ∀ k, (encode P).testBit k = true → v.testBit k = false := by
  constructor
  · intro e k hk
    obtain ⟨i,rfl⟩ := (spec _ _).mp hk
    exact (isRow_spec h _ _).mpr (e _)
  · intro e i
    exact (isRow_spec h _ _).mp (e _ ((bit P i _).mpr rfl))

theorem pass (h : isRow n v = true) (d : Double E) :
    compatible d (colors n v) ↔ (key d &&& v) = 0 := by
  rw [compatible,fits_iff h,fits_iff h]
  constructor
  · rintro ⟨p,q⟩
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,key,both,Nat.testBit_or]
    by_cases e : (encode (pair d).1).testBit k = true ∨ (encode (pair d).2).testBit k = true
    · have f := e.elim (p k) (q k)
      simp [f]
    · simp only [not_or,Bool.not_eq_true] at e
      simp [e.1,e.2]
  · intro e
    have ht (k) := congrArg (fun a : ℕ => a.testBit k) e
    simp only [Nat.testBit_and,key,both,Nat.testBit_or] at ht
    constructor <;> intro k g <;> simpa [g] using ht k

def atoms (g : Patch (Fin n)) := (Search.all g).map encode

theorem mem_atoms {g : Patch (Fin n)} {a : ℕ} :
    a ∈ atoms g ↔ ∃ P : Drawing g.edge, encode P.val = a := by
  simp only [atoms,List.mem_map,Search.mem_all]
  constructor
  · rintro ⟨_,⟨P,rfl⟩,e⟩
    exact ⟨P,e⟩
  · rintro ⟨P,rfl⟩
    exact ⟨_,⟨P,rfl⟩,rfl⟩

theorem exists_key {g : Patch (Fin n)} {c : ℕ} :
    (∃ d : Double g.edge, key d = c) ↔
      ∃ p ∈ atoms g, ∃ q ∈ atoms g, (p ||| q) = c := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨_,mem_atoms.mpr ⟨⟨_,d.property.choose_spec.1⟩,rfl⟩,
      _,mem_atoms.mpr ⟨⟨_,d.property.choose_spec.2.1⟩,rfl⟩,rfl⟩
  · rintro ⟨p,hp,q,hq,rfl⟩
    obtain ⟨P,rfl⟩ := mem_atoms.mp hp
    obtain ⟨Q,rfl⟩ := mem_atoms.mp hq
    let d : Double g.edge := ⟨code P.val Q.val,⟨(P.val,Q.val),P.property,Q.property,rfl⟩⟩
    exact ⟨d,key_eq.mpr rfl⟩

assert_kernel_only pass
assert_kernel_only exists_key
end
end TetraStereo.Clar.Masks
