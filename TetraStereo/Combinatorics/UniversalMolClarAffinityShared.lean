module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityQuad

@[expose] public section

/-! # Counting common bright strings from the two same-axis masks -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def matchBit (C : Site → Tri) (s : Bool) (i : Tri) :=
  decide (C (.inr i) = C (.inl (step s i)))

def weight3 (x : Seed) : ℕ := x.1.toNat + x.2.1.toNat + x.2.2.toNat

def mask (C : Site → Tri) (s : Bool) : Seed := seeds.symm (matchBit C s)

theorem mask_weight (C : Site → Tri) (s : Bool) : weight3 (mask C s) = hits C s := by
  have e (a b : Tri) : (decide (a = b)).toNat = agree a b := by
    by_cases h : a = b <;> simp [h,agree]
  change (matchBit C s 0).toNat + (matchBit C s 1).toNat + (matchBit C s 2).toNat = _
  simp only [matchBit,e,hits,Fin.sum_univ_three]

def common (a b : Seed) (z : Site → Bool) : Prop :=
  (∀ i, atBit a i = true → z (.inr i) ≠ z (.inl i)) ∧
  (∀ i, atBit b i = true → z (.inr i) ≠ z (.inl (turn i)))

private def pass (a x y : Seed) : Bool :=
  (!a.1 || (x.1 != y.1)) && (!a.2.1 || (x.2.1 != y.2.1)) &&
  (!a.2.2 || (x.2.2 != y.2.2))

private def both (a b x y : Seed) : Bool :=
  pass a x y && pass b x (y.2.1,y.2.2,y.1)

private def labels : Seed × Seed ≃ (Site → Bool) where
  toFun p := Sum.elim (atBit p.2) (atBit p.1)
  invFun z := (seeds.symm fun i => z (.inr i),seeds.symm fun i => z (.inl i))
  left_inv _ := rfl
  right_inv z := by
    funext i
    rcases i with i|i <;> fin_cases i <;> rfl

private theorem check (a b x y : Seed) :
    common a b (labels (x,y)) ↔ both a b x y = true := by
  have all3 (p : Tri → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
    ⟨fun v => ⟨v 0,v 1,v 2⟩,fun v i => by fin_cases i;exact v.1;exact v.2.1;exact v.2.2⟩
  have f (a x y : Bool) : (a = true → x ≠ y) ↔ (!a || x != y) = true := by decide +revert
  simp only [common,all3,both,pass,Bool.and_eq_true,←f]
  simp [labels,atBit,turn,and_assoc]

private def eight (f : Seed → ℕ) :=
  f (false,false,false) + f (false,false,true) +
  f (false,true,false) + f (false,true,true) +
  f (true,false,false) + f (true,false,true) +
  f (true,true,false) + f (true,true,true)

private theorem full (f : Seed → ℕ) : (∑ i, f i) = eight f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eight]
  omega

def commonSize (n : ℕ) := if n = 0 then 64 else if n = 1 then 16 else if n = 2 then 4 else 2

private theorem shared_count : ∀ a b, weight3 a = weight3 b →
    (eight fun x => eight fun y => (both a b x y).toNat) = commonSize (weight3 a) := by
  decide +kernel

theorem shared_size {a b : Seed} (e : weight3 a = weight3 b) :
    (univ.filter (common a b)).card = commonSize (weight3 a) := by
  have m : (univ.filter (common a b)).card =
      ∑ z : Site → Bool, if common a b z then 1 else 0 := by
    simp
  rw [m,←Equiv.sum_comp labels,Fintype.sum_prod_type]
  have n (x y) : (if common a b (labels (x,y)) then 1 else 0) = (both a b x y).toNat := by
    simp only [check]
    cases both a b x y <;> rfl
  simp only [n,full]
  exact shared_count a b e

assert_kernel_only shared_size

end
end TetraStereo.Clar.Affinity
