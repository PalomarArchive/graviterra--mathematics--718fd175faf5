module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchTripleChecks

@[expose] public section

/-! # Eliminating an adjacent first pair -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem case01 {u : Rays} (t : Equal {s₀,s₁} u) : False := by
  obtain ⟨v,g,x0,x1⟩ := t.pair
    (i := s₀) (j := s₁)
    (by decide) (by decide) (by decide)
  have c2 := g.next (T := {s₂}) (by decide)
  have c3 := g.next (T := {s₃}) (by decide)
  have c4 := g.next (T := {s₄}) (by decide)
  simp only [pure,D,value,slots,x0,x1] at c2 c3 c4
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,inner,vx,vy] at c2 c3 c4
  obtain ⟨x,y,h2,v2⟩ := pinned (a := 2) (b := 1) (c := 0)
    (by norm_num) (g.unit s₂) (by rw [s₂]; linarith only [c2])
  obtain ⟨z,w,h3,v3⟩ := pinned (a := 2) (b := 2) (c := 0)
    (by norm_num) (g.unit s₃) (by rw [s₃]; linarith only [c3])
  obtain ⟨p,q,h4,v4⟩ := pinned (a := 2) (b := 2) (c := 0)
    (by norm_num) (g.unit s₄) (by rw [s₄]; linarith only [c4])
  have e23 := g.next (T := {s₂,s₃}) (by decide)
  have e24 := g.next (T := {s₂,s₄}) (by decide)
  have e34 := g.next (T := {s₃,s₄}) (by decide)
  simp only [pure,D,value,slots,x0,x1,v2,v3,v4] at e23 e24 e34
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,pin] at e23 e24 e34
  refine cert01 h2 h3 h4 ?_ ?_ ?_
  · linarith only [e23]
  · linarith only [e24]
  · linarith only [e34]

assert_kernel_only case01

end
end TetraStereo.Clar.Affinity.Batch
