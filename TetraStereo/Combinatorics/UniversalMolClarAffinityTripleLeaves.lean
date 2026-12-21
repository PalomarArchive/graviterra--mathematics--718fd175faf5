module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleScheme

@[expose] public section

/-! # Exact factorization on every three-round branch -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def leaf (p : Prefix) (r t : Bool) : Site → Bool :=
  Sum.elim ![p.i,p.j,p.l] ![p.k,t,r]

def amp (b : Bool) (z : Site → Bool) := block (readout.setting z) b z

theorem leaf_history (z) : leaf (history z) (z s₅) (z s₃) = z := by
  funext i
  rcases each i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem leaf_A (p : Prefix) (r t) : term (gates p) false (leaf p r t) = p.A r t := by
  rw [term_links,Fin.prod_univ_three]
  change link (embed p.f) (embed p.e) * circular t p.x *
    link (embed (p.finish r)) (embed p.g) = _
  rw [contraction,contraction,pair_comm p.f,pair_comm (p.finish r),Prefix.A,Prefix.left,
    Complex.ofReal_mul,Prefix.a]
  ring

theorem leaf_B (p : Prefix) (r t) : term (gates p) true (leaf p r t) = p.B r t := by
  rw [term_links,Fin.prod_univ_three]
  change link (embed p.f) (embed p.x) * circular t p.g *
    link (embed (p.finish r)) (embed p.e) = _
  rw [contraction,contraction,pair_comm p.f,pair_comm (p.finish r),Prefix.B,Prefix.right,
    Complex.ofReal_mul,Prefix.b]
  ring

theorem amp_leaf (p : Prefix) (r t b) : amp b (leaf p r t) = p.amp r t b := by
  change block (gates p) b (leaf p r t) = _
  rw [block,leaf_A,leaf_B,Prefix.amp]

theorem amp_equal (z : Site → Bool) :
    Complex.normSq (amp false z) = Complex.normSq (amp true z) := by
  obtain ⟨p,r,t,rfl⟩ : ∃ p r t, leaf p r t = z := ⟨_,_,_,leaf_history z⟩
  rw [amp_leaf,amp_leaf,Prefix.prob,Prefix.prob]

assert_kernel_only amp_leaf
assert_kernel_only amp_equal

end
end TetraStereo.Clar.Affinity.Triple
