module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenCoinOverlap

@[expose] public section

/-! # Masks with pairs of equal colors around every selected cycle -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri} {r : Bool}

def posAt : Site → Tri := Sum.elim id id

def black (i : Site) : Bool := decide (posAt i = 2)

/-- In cycle order, ZZ ZZ XX or ZZ XX YY. -/
def band (r : Bool) (i : Site) := if r then colorOf (black i) else posAt i

def commonFlag (r : Bool) (z : Site → Bool) :=
  (z (.inr 0) != z (.inl 0)) && (z (.inr 1) != z (.inl 1)) &&
  (z (.inr 2) != z (.inl 2)) && (!r || (z (.inr 0) != z (.inl 1)))

theorem band_hits (r : Bool) : hits (band r) false = 3 ∧
    hits (band r) true = (if r then 1 else 0) := by
  cases r <;> unfold hits <;> rw [Fin.sum_univ_three,Fin.sum_univ_three] <;> decide +kernel

theorem common_flag (w : Bright F (band r)) (z : Site → Bool) :
    commonFlag r z = true ↔ term F false z ≠ 0 ∧ term F true z ≠ 0 := by
  rw [w.accepts,w.accepts]
  have e (s) : atBit (mask (band r) s) = matchBit (band r) s := seeds.apply_symm_apply _
  have all3 (p : Tri → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
    constructor
    · exact fun h => ⟨h _,h _,h _⟩
    rintro ⟨a,b,c⟩ i
    fin_cases i
    · exact a
    · exact b
    exact c
  cases r <;>
    simp [e,commonFlag,all3,matchBit,step,turn,band,colorOf,posAt,black,and_assoc]

private def bits6 : Seed × Seed ≃ (Site → Bool) :=
  (Equiv.prodCongr seeds seeds).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem common_count (r : Bool) :
    (∑ z : Site → Bool, (commonFlag r z).toNat) = if r then 4 else 8 := by
  rw [←Equiv.sum_comp bits6]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  cases r <;> decide +kernel

assert_kernel_only common_flag
assert_kernel_only common_count

end
end TetraStereo.Clar.Hidden
