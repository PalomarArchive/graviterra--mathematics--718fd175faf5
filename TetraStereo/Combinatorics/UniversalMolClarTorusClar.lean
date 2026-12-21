module

public import TetraStereo.Combinatorics.UniversalMolClarTorusUpper
public import TetraStereo.Combinatorics.UniversalMolClarTorusBoundary

@[expose] public section

/-! # The connected chain has Clar number seven times its length

Every tile simultaneously carries its seven-sextet cover. The marked
vertices bound every other cover, including those using bridge faces.
Solidity then gives the same optimum for general alternating packings
and the sharp two-axis readout law.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {h n : ℕ}

def copied (tag : Circle.Site → Option (Fin n)) (r : Idx h) : Option (Fin (n*h)) :=
  (tag r.2).map (fun k => finProdFinEquiv (k,r.1))

theorem copied_tag (tag : Circle.Site → Option (Fin n)) (r : Idx h) (k : Fin n) (i : Fin h) :
    copied tag r = some (finProdFinEquiv (k,i)) ↔ tag r.2 = some k ∧ r.1 = i := by
  unfold copied
  cases a : tag r.2 <;> simp [Prod.mk.injEq]

theorem copied_card (tag : Circle.Site → Option (Fin n)) (k : Fin n) (i : Fin h) :
    (univ.filter fun r : Idx h => copied tag r = some (finProdFinEquiv (k,i))).card =
      (univ.filter fun x => tag x = some k).card := by
  symm
  refine card_bij (fun x _ => (i,x)) ?_ ?_ ?_
  · exact fun x m => mem_filter.mpr
      ⟨mem_univ _,(copied_tag _ _ _ _).mpr ⟨(mem_filter.mp m).2,rfl⟩⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  · intro r m
    obtain ⟨a,b⟩ := (copied_tag _ _ _ _).mp (mem_filter.mp m).2
    exact ⟨r.2,mem_filter.mpr ⟨mem_univ _,a⟩,Prod.ext b.symm rfl⟩

theorem replicate (h : ℕ) (s : Sextets Patch50.G.edge n) :
    Sextets (edge h) (n*h) := by
  obtain ⟨P,Q,tag,hp,hq,moved,ne,sz⟩ := s
  refine ⟨stack (fun _ => P),stack (fun _ => Q),copied tag,
    stack_allowed (fun _ => hp),stack_allowed (fun _ => hq),?_,?_,?_⟩
  · rintro ⟨i,r⟩
    simp only [stack_apply,stack_inverse,copied,moved]
  · rintro ⟨i,r⟩ hr eq
    exact ne r (fun e => hr (by simp [copied,e])) (Prod.mk.inj eq).2
  · intro t
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective t
    exact (copied_card tag k i).trans (sz k)

theorem lower (h : ℕ) : Sextets (edge h) (7*h) := replicate h Patch50.lower

theorem clar (h : ℕ) : ClarNumber (edge h) (7*h) := ⟨lower h,fun _ => upper⟩

theorem packing (h : ℕ) : Pack (edge h) (7*h) ∧ ∀ n, Pack (edge h) n → n ≤ 7*h :=
  (Hex.packing_iff (solid h)).mp (clar h)

theorem sharp (h : ℕ) (pos : 0 < h) : Sharp (edge h) (7*h) := by
  let : Nonempty (Idx h) := ⟨(⟨0,pos⟩,0)⟩
  exact Hex.solid_law (solid h) (clar h)

assert_kernel_only replicate
assert_kernel_only clar
assert_kernel_only packing
assert_kernel_only sharp
end
end TetraStereo.Clar.Torus
