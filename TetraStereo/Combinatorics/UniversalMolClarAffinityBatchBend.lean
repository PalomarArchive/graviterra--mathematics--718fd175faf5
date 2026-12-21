module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchArc

@[expose] public section

/-! # Eliminating three-site prefixes with one two-vertex arc -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem case013 {u : Rays} (t : Equal {s₀,s₁,s₃} u) : False := by
  obtain ⟨v,g,x0,x1,x3⟩ := t.triple
    (i := s₀) (j := s₁) (k := s₃)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 := g.next (T := {s₂}) (by decide)
  have c4 := g.next (T := {s₄}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x3] at c2 c4 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,vz] at c2 c4 c5
  obtain ⟨x,y,h2,v2⟩ := pinned (a := 2) (b := 1) (c := 1)
    (by norm_num) (g.unit s₂) (by rw [s₂]; linarith only [c2])
  obtain ⟨z,w,h4,v4⟩ := pinned (a := 2) (b := 2) (c := 1)
    (by norm_num) (g.unit s₄) (by rw [s₄]; linarith only [c4])
  obtain ⟨p,q,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 2)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e24 := g.next (T := {s₂,s₄}) (by decide)
  have e25 := g.next (T := {s₂,s₅}) (by decide)
  have e45 := g.next (T := {s₄,s₅}) (by decide)
  have e245 := g.next (T := {s₂,s₄,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x3,v2,v4,v5] at e24 e25 e45 e245
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,half_five,half_six,sextic,quartic,inner,vx,vy,vz,pin] at e24 e25 e45 e245
  refine cert013 h2 h4 h5 ?_ ?_ ?_ ?_
  · linarith only [e24]
  · linarith only [e25]
  · linarith only [e45]
  · linarith only [e245]

assert_kernel_only case013

theorem case014 {u : Rays} (t : Equal {s₀,s₁,s₄} u) : False := by
  obtain ⟨v,g,x0,x1,x4⟩ := t.triple
    (i := s₀) (j := s₁) (k := s₄)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 := g.next (T := {s₂}) (by decide)
  have c3 := g.next (T := {s₃}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x4] at c2 c3 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,vz] at c2 c3 c5
  obtain ⟨x,y,h2,v2⟩ := pinned (a := 2) (b := 1) (c := 2)
    (by norm_num) (g.unit s₂) (by rw [s₂]; linarith only [c2])
  obtain ⟨z,w,h3,v3⟩ := pinned (a := 2) (b := 2) (c := 1)
    (by norm_num) (g.unit s₃) (by rw [s₃]; linarith only [c3])
  obtain ⟨p,q,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 1)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e23 := g.next (T := {s₂,s₃}) (by decide)
  have e25 := g.next (T := {s₂,s₅}) (by decide)
  have e35 := g.next (T := {s₃,s₅}) (by decide)
  have e235 := g.next (T := {s₂,s₃,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x1,x4,v2,v3,v5] at e23 e25 e35 e235
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,half_five,half_six,sextic,quartic,inner,vx,vy,vz,pin] at e23 e25 e35 e235
  refine cert014 h2 h3 h5 ?_ ?_ ?_ ?_
  · linarith only [e23]
  · linarith only [e25]
  · linarith only [e35]
  · linarith only [e235]

assert_kernel_only case014

end
end TetraStereo.Clar.Affinity.Batch
