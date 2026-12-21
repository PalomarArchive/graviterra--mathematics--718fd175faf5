module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchBend

@[expose] public section

/-! # Eliminating the alternating triple -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem case024 {u : Rays} (t : Equal {s₀,s₂,s₄} u) : False := by
  obtain ⟨v,g,x0,x2,x4⟩ := t.triple
    (i := s₀) (j := s₂) (k := s₄)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c1 := g.next (T := {s₁}) (by decide)
  have c3 := g.next (T := {s₃}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x2,x4] at c1 c3 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,vz] at c1 c3 c5
  obtain ⟨x,y,h1,v1⟩ := pinned (a := 1) (b := 1) (c := 2)
    (by norm_num) (g.unit s₁) (by rw [s₁]; linarith only [c1])
  obtain ⟨z,w,h3,v3⟩ := pinned (a := 2) (b := 1) (c := 1)
    (by norm_num) (g.unit s₃) (by rw [s₃]; linarith only [c3])
  obtain ⟨p,q,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 1)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e13 := g.next (T := {s₁,s₃}) (by decide)
  have e15 := g.next (T := {s₁,s₅}) (by decide)
  have e35 := g.next (T := {s₃,s₅}) (by decide)
  have e135 := g.next (T := {s₁,s₃,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x2,x4,v1,v3,v5] at e13 e15 e35 e135
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,half_five,half_six,sextic,quartic,inner,vx,vy,vz,pin] at e13 e15 e35 e135
  refine cert024 h1 h3 h5 ?_ ?_ ?_ ?_
  · linarith only [e13]
  · linarith only [e15]
  · linarith only [e35]
  · linarith only [e135]

assert_kernel_only case024

end
end TetraStereo.Clar.Affinity.Batch
