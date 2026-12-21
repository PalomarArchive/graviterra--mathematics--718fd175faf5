module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenGauge
public import TetraStereo.Combinatorics.UniversalMolClarAffinityPalette

@[expose] public section

/-! # The two sublattice gauge changes preserve Pauli colors -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section

private def first (u : Dir) : Dir := ⟨-u.x,-u.y,u.z⟩
private def last (u : Dir) : Dir := ⟨u.x,-u.y,-u.z⟩

private theorem first_axis {a : Bra} {c : Tri} (h : OnAxis a c) :
    OnAxis (fun b => if b then -a b else a b) c := by
  have e : direction (fun b => if b then -a b else a b) = first (direction a) := by
    simp [direction,raw,weight,first]
    constructor <;> ring
  refine ⟨by simpa [weight] using h.1,?_⟩
  rw [e]
  rcases h.2 with q|q <;> rw [q] <;> fin_cases c <;> norm_num [first,pole,Affinity.flip]

private theorem last_axis {a : Bra} {c : Tri} (h : OnAxis a c) :
    OnAxis (fun b => a (!b)) c := by
  have m : weight (fun b => a (!b)) = weight a := by simp [weight,add_comm]
  have e : direction (fun b => a (!b)) = last (direction a) := by
    rw [direction,m]
    simp [direction,raw,last]
    refine ⟨?_,?_,?_⟩ <;> ring
  refine ⟨m.trans h.1,?_⟩
  rw [e]
  rcases h.2 with q|q <;> rw [q] <;> fin_cases c <;> norm_num [last,pole,Affinity.flip]

theorem gauge_palette {I : Type*} {F : Sites I → Bool → Bra} {C : Sites I → Tri}
    (p : Palette F C) : Palette (gauge F) C := by
  refine ⟨gauge_frame p.frame,?_⟩
  rintro (i|i) z
  · exact first_axis (p.pin _ _)
  exact last_axis (p.pin _ _)

assert_kernel_only gauge_palette

end
end TetraStereo.Clar.Hidden
