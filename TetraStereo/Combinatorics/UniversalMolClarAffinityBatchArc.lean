module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchFar

@[expose] public section

/-! # Eliminating a three-vertex arc -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem case012 {u : Rays} (t : Equal {s₀,s₁,s₂} u) : False := by
  obtain ⟨v,g,x0,x1,x2⟩ := t.triple
    (i := s₀) (j := s₁) (k := s₂)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 := g.next (T := {s₃}) (by decide)
  have c4 := g.next (T := {s₄}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x2] at c3 c4 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,vz] at c3 c4 c5
  obtain ⟨x,y,h3,v3⟩ := pinned (a := 2) (b := 2) (c := 1)
    (by norm_num) (g.unit s₃) (by rw [s₃]; linarith only [c3])
  obtain ⟨z,w,h4,v4⟩ := pinned (a := 2) (b := 2) (c := 2)
    (by norm_num) (g.unit s₄) (by rw [s₄]; linarith only [c4])
  obtain ⟨p,q,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 2)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e34 := g.next (T := {s₃,s₄}) (by decide)
  have e35 := g.next (T := {s₃,s₅}) (by decide)
  have e45 := g.next (T := {s₄,s₅}) (by decide)
  have e345 := g.next (T := {s₃,s₄,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x2,v3,v4,v5] at e34 e35 e45 e345
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,half_five,half_six,sextic,quartic,inner,vx,vy,vz,pin] at e34 e35 e45 e345
  refine cert012 h3 h4 h5 ?_ ?_ ?_ ?_
  · linarith only [e34]
  · linarith only [e35]
  · linarith only [e45]
  · linarith only [e345]

assert_kernel_only case012

end
end TetraStereo.Clar.Affinity.Batch
