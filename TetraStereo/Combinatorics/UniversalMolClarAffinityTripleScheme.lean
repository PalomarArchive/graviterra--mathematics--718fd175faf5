module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTriplePhase

@[expose] public section

/-! # Fixed parallel rounds with arbitrary dependence on earlier binary reports -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

/-- The layer fixes when a spin is measured. Its basis may depend on the
entire labeled history of the earlier layers, including other blocks. -/
structure Scheme (V : Type*) (m : ℕ) where
  layer : V → Fin m
  setting : (V → Bool) → V → Bool → Bra

structure Scheme.Valid {V : Type*} {m : ℕ} (s : Scheme V m) : Prop where
  frame : ∀ z i, Frame (s.setting z i)
  causal : ∀ z w i, (∀ j, s.layer j < s.layer i → z j = w j) → s.setting z i = s.setting w i

def history (z : Site → Bool) : Prefix := ⟨z s₀,z s₂,z s₁,z s₄⟩

def stageOf : Site → Fin 3 :=
  Sum.elim ![0,0,1] ![1,2,2]

def gates (p : Prefix) : Site → Bool → Bra :=
  Sum.elim ![fun b => embed (zAxis b), fun b => embed (xAxis b),
              fun b => embed (split p.e p.x b)]
    ![fun b => embed (split p.e p.x b), yAxis, fun b => embed (p.finish b)]

def readout : Scheme Site 3 := ⟨stageOf,fun z => gates (history z)⟩

theorem each (i : Site) :
    i = s₀ ∨ i = s₁ ∨ i = s₂ ∨ i = s₃ ∨ i = s₄ ∨ i = s₅ := by
  revert i
  decide +kernel

theorem raw_valid (E X Y : Bool → Bra) (M : Bool → Bool → Bool → Bra)
    (R : Prefix → Bool → Bra)
    (he : Frame E) (hx : Frame X) (hy : Frame Y) (hm : ∀ i j, Frame (M i j))
    (hr : ∀ p, Frame (R p)) :
    (Scheme.mk stageOf (fun z =>
      Sum.elim ![E,X,M (z s₀) (z s₂)] ![M (z s₀) (z s₂),Y,R (history z)])).Valid := by
  constructor
  · intro z i
    rcases each i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact he
    · exact hm (z s₀) (z s₂)
    · exact hx
    · exact hy
    · exact hm (z s₀) (z s₂)
    exact hr (history z)
  intro z w i h
  have second (e : 1 ≤ (stageOf i).val) : M (z s₀) (z s₂) = M (w s₀) (w s₂) :=
    congrArg₂ M (h s₀ (show 0 < (stageOf i).val from e)) (h s₂ (show 0 < (stageOf i).val from e))
  have third (e : 2 ≤ (stageOf i).val) : history z = history w := by
    have a := h s₀ (show 0 < (stageOf i).val by omega)
    have b := h s₂ (show 0 < (stageOf i).val by omega)
    have c := h s₁ (show 1 < (stageOf i).val from e)
    have d := h s₄ (show 1 < (stageOf i).val from e)
    simp only [history,a,b,c,d]
  rcases each i with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact second (by decide)
  · rfl
  · rfl
  · exact second (by decide)
  exact congrArg R (third (by decide))

theorem readout_valid : readout.Valid :=
  raw_valid (fun b => embed (zAxis b)) (fun b => embed (xAxis b)) yAxis
    (fun i j b => embed (split (zAxis i) (xAxis j) b)) (fun p b => embed (p.finish b))
    zOrtho.frame xOrtho.frame yFrame (fun i j => (split_ortho (zAxis i) (xAxis j)).frame)
    (fun p => p.finish_ortho.frame)

assert_kernel_only readout_valid

end
end TetraStereo.Clar.Affinity.Triple
