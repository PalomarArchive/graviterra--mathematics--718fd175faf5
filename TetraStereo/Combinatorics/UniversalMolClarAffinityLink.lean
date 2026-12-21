module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityPhase

@[expose] public section

/-! # The total phase index is fixed by the number of equal-color edges -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Site → Bool → Bra} {C : Site → Tri}

def zCount (c : Tri) : ℕ := if c = 0 then 1 else 0

def index (c d : Tri) := agree c d + zCount c + zCount d + 1

def Indexed (F : Site → Bool → Bra) (C : Site → Tri) : Prop :=
  ∀ i j u v, Phase (index (C (.inr i)) (C (.inl j)))
    (link (F (.inr i) u) (F (.inl j) v))

def charge (C : Site → Tri) (s : Bool) : ℕ :=
  ∑ i, index (C (.inr i)) (C (.inl (step s i)))

theorem balance (C : Site → Tri) (s : Bool) :
    charge C s = hits C s + (∑ i, zCount (C (.inr i))) + (∑ j, zCount (C (.inl j))) + 3 := by
  have e := Equiv.sum_comp (step s) (fun j => zCount (C (.inl j)))
  simp only [charge,hits,index,sum_add_distrib,e]
  simp [Tri]

theorem Indexed.term_phase (p : Indexed F C) (z : Site → Bool) (s : Bool) :
    Phase (charge C s) (term F s z) := by
  rw [term_links,charge]
  exact Phase.prod _ _ _ fun i => p i (step s i) _ _

theorem Indexed.cross (p : Indexed F C) (e : hits C false = hits C true) (z : Site → Bool) :
    (conj (term F false z) * term F true z).re = 0 ∨
    (conj (term F false z) * term F true z).im = 0 := by
  have u := p.term_phase z false
  have v := p.term_phase z true
  rw [balance,e,←balance] at u
  exact u.cross v

assert_kernel_only Indexed.cross

end
end TetraStereo.Clar.Affinity
