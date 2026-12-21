module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityWord

@[expose] public section

/-! # Exact two-site multiplicities for the four ordered matching pairs -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

abbrev Quad := Bool × Bool × Bool × Bool

def key (i j : Site) (p q : Site → Bool) : Quad := (p i,p j,q i,q j)

/-- Multiplicities after fixing the two local ket and bra input bits,
identifying the spectator bits in the two configurations. -/
def count (s t : Bool) (i j : Site) (r : Quad) : ℕ :=
  ∑ x : Seed, ∑ y : Seed,
    if key i j (pattern s x) (pattern t y) = r ∧
      complete i j (pattern s x) (pattern t y) = true then 1 else 0

def tie (r : Quad) : ℕ := if r.1 = r.2.1 ∧ r.2.2.1 = r.2.2.2 then 1 else 0
def same (r : Quad) : ℕ := if r.1 = r.2.2.1 ∧ r.2.1 = r.2.2.2 then 1 else 0
def exchange (r : Quad) : ℕ := if r.1 = r.2.2.2 ∧ r.2.1 = r.2.2.1 then 1 else 0

def expected (s t : Bool) (i j : Site) (r : Quad) : ℕ :=
  if s = t then
    if joined s i j then 4 * tie r else 2 * same r
  else
    if isLeft i = isLeft j then exchange r else tie r


private def over (f : Seed → ℕ) : ℕ :=
  f (false,false,false) + f (false,false,true) +
  f (false,true,false) + f (false,true,true) +
  f (true,false,false) + f (true,false,true) +
  f (true,true,false) + f (true,true,true)

private theorem unfold_over (f : Seed → ℕ) : (∑ x, f x) = over f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,over]
  omega

private def fast (s t : Bool) (i j : Site) (r : Quad) : ℕ :=
  over fun x =>
    if pattern s x i = r.1 ∧ pattern s x j = r.2.1 then
      over fun y =>
        if pattern t y i = r.2.2.1 ∧ pattern t y j = r.2.2.2 ∧
          complete i j (pattern s x) (pattern t y) = true then 1 else 0
    else 0

private theorem count_fast (s t : Bool) (i j : Site) (r : Quad) :
    count s t i j r = fast s t i j r := by
  rcases r with ⟨a,b,c,d⟩
  simp only [count,fast,←unfold_over]
  apply sum_congr rfl
  intro x _
  by_cases w : pattern s x i = a ∧ pattern s x j = b
  · rw [ite_eq_left w]
    simp [key,w.1,w.2,and_assoc]
  rw [ite_eq_right w]
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨h,_⟩
  simp only [key,Prod.mk.injEq] at h
  exact w ⟨h.1,h.2.1⟩

private def correct (s t : Bool) (i : Site) : Prop :=
  ∀ (j : Site), i ≠ j → ∀ r, fast s t i j r = expected s t i j r

private theorem branch_false_false (i : Site) : correct false false i := by
  cases i with
  | inl l => fin_cases l <;> unfold correct <;> decide +kernel
  | inr r => fin_cases r <;> unfold correct <;> decide +kernel

private theorem branch_false_true (i : Site) : correct false true i := by
  cases i with
  | inl l => fin_cases l <;> unfold correct <;> decide +kernel
  | inr r => fin_cases r <;> unfold correct <;> decide +kernel

private theorem branch_true_false (i : Site) : correct true false i := by
  cases i with
  | inl l => fin_cases l <;> unfold correct <;> decide +kernel
  | inr r => fin_cases r <;> unfold correct <;> decide +kernel

private theorem branch_true_true (i : Site) : correct true true i := by
  cases i with
  | inl l => fin_cases l <;> unfold correct <;> decide +kernel
  | inr r => fin_cases r <;> unfold correct <;> decide +kernel

theorem count_eq (s t : Bool) (i j : Site) (h : i ≠ j) (r : Quad) :
    count s t i j r = expected s t i j r := by
  rw [count_fast]
  cases s <;> cases t
  · exact branch_false_false i j h r
  · exact branch_false_true i j h r
  · exact branch_true_false i j h r
  exact branch_true_true i j h r

assert_kernel_only count_eq

end
end TetraStereo.Clar.Affinity
