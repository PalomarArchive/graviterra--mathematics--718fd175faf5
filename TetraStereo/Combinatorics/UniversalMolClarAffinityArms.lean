module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityCharge

@[expose] public section

/-! # The five-arm statistic and its second moments -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

def spokeSum (F : Site → Z → Bra) (i : Site) (z : Site → Z) :=
  ∑ j ∈ spokes i, arm (adjacent i j) * radial F i j z

theorem avg_spoke (f : ∀ l, Frame (F l)) (i : Site) (b : Bool) :
    avg F b (spokeSum F i) =
      ∑ j ∈ spokes i, arm (adjacent i j) * rate (adjacent i j) b * moment F i j := by
  simp only [avg,spokeSum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j e
  have h := first_radial f ((spoke _ _).mp e) b
  rw [mul_assoc,←h,avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem square_spoke (F : Site → Z → Bra) (i : Site) :
    paired F (fun z => spokeSum F i z ^ 2) =
      ∑ j ∈ spokes i, ∑ k ∈ spokes i, arm (adjacent i j) * arm (adjacent i k) *
        paired F (fun z => radial F i j z * radial F i k z) := by
  simp only [paired_sum,spokeSum,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bound_spoke (f : ∀ l, Frame (F l)) (i : Site) (b : Bool)
    (bal : b = true → Balanced (F i)) :
    paired F (fun z => spokeSum F i z ^ 2) ≤
      2 * (∑ j ∈ spokes i, ceilingMoment b (adjacent i j) * moment F i j) + 2 * overhead b := by
  rw [square_spoke]
  have e := sum_le_sum (s := spokes i) fun j hj => sum_le_sum (s := spokes i) fun k hk =>
    charge_bound f ((spoke i j).mp hj) ((spoke i k).mp hk) b bal
  simp only [sum_add_distrib] at e
  have x := sum_le_sum (s := spokes i) fun j h => charge_sum F b ((spoke i j).mp h)
  have t : (∑ j ∈ spokes i, ∑ k ∈ spokes i, chargeAt F b i k j) =
      ∑ j ∈ spokes i, ∑ k ∈ spokes i, chargeAt F b i j k := sum_comm
  rw [t] at e
  refine (e.trans (add_le_add x x)).trans_eq ?_
  simp only [edgeCost,sum_add_distrib,extras]
  ring

def centeredScore (F : Site → Z → Bra) (i : Site) (z : Site → Z) := spokeSum F i z - 3

theorem center_mean (f : ∀ l, Frame (F l)) (i : Site) (b : Bool) :
    avg F b (centeredScore F i) = avg F b (spokeSum F i) - 3 := by
  simp only [avg,centeredScore,mul_sub,sum_sub_distrib,←sum_mul,law_total f,one_mul]

theorem center_square (f : ∀ l, Frame (F l)) (i : Site) :
    paired F (fun z => centeredScore F i z ^ 2) =
      paired F (fun z => spokeSum F i z ^ 2) - 6 * paired F (spokeSum F i) + 18 := by
  have id (b : Bool) : avg F b (fun z => centeredScore F i z ^ 2) =
      avg F b (fun z => spokeSum F i z ^ 2) - 6 * avg F b (spokeSum F i) + 9 := by
    have pt (z) : law F b z * centeredScore F i z ^ 2 =
        law F b z * spokeSum F i z ^ 2 - 6 * (law F b z * spokeSum F i z) +
        law F b z * 9 := by unfold centeredScore;ring
    simp only [avg,pt,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,law_total f,one_mul]
  simp only [paired,id]
  ring

assert_kernel_only bound_spoke

end
end TetraStereo.Clar.Affinity
