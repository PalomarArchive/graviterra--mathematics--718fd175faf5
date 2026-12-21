module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchNear

@[expose] public section

/-! # Eliminating the other first pairs -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

theorem case02 {u : Rays} (t : Equal {s₀,s₂} u) : False := by
  obtain ⟨v,g,x0,x2⟩ := t.pair
    (i := s₀) (j := s₂)
    (by decide) (by decide) (by decide)
  have c1 := g.next (T := {s₁}) (by decide)
  have c3 := g.next (T := {s₃}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x2] at c1 c3 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,inner,vx,vy] at c1 c3 c5
  obtain ⟨x,y,h1,v1⟩ := pinned (a := 1) (b := 1) (c := 0)
    (by norm_num) (g.unit s₁) (by rw [s₁]; linarith only [c1])
  obtain ⟨z,w,h3,v3⟩ := pinned (a := 2) (b := 1) (c := 0)
    (by norm_num) (g.unit s₃) (by rw [s₃]; linarith only [c3])
  obtain ⟨p,q,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 0)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e13 := g.next (T := {s₁,s₃}) (by decide)
  have e15 := g.next (T := {s₁,s₅}) (by decide)
  have e35 := g.next (T := {s₃,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x2,v1,v3,v5] at e13 e15 e35
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,pin] at e13 e15 e35
  refine cert02 h1 h3 h5 ?_ ?_ ?_
  · linarith only [e13]
  · linarith only [e15]
  · linarith only [e35]

assert_kernel_only case02

theorem case03 {u : Rays} (t : Equal {s₀,s₃} u) : False := by
  obtain ⟨v,g,x0,x3⟩ := t.pair
    (i := s₀) (j := s₃)
    (by decide) (by decide) (by decide)
  have c1 := g.next (T := {s₁}) (by decide)
  have c2 := g.next (T := {s₂}) (by decide)
  have c4 := g.next (T := {s₄}) (by decide)
  have c5 := g.next (T := {s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x3] at c1 c2 c4 c5
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,inner,vx,vy] at c1 c2 c4 c5
  obtain ⟨x,y,h1,v1⟩ := pinned (a := 1) (b := 2) (c := 0)
    (by norm_num) (g.unit s₁) (by rw [s₁]; linarith only [c1])
  obtain ⟨z,w,h2,v2⟩ := pinned (a := 2) (b := 1) (c := 0)
    (by norm_num) (g.unit s₂) (by rw [s₂]; linarith only [c2])
  obtain ⟨p,q,h4,v4⟩ := pinned (a := 2) (b := 1) (c := 0)
    (by norm_num) (g.unit s₄) (by rw [s₄]; linarith only [c4])
  obtain ⟨a,b,h5,v5⟩ := pinned (a := 1) (b := 2) (c := 0)
    (by norm_num) (g.unit s₅) (by rw [s₅]; linarith only [c5])
  have e12 := g.next (T := {s₁,s₂}) (by decide)
  have e14 := g.next (T := {s₁,s₄}) (by decide)
  have e15 := g.next (T := {s₁,s₅}) (by decide)
  have e24 := g.next (T := {s₂,s₄}) (by decide)
  have e45 := g.next (T := {s₄,s₅}) (by decide)
  simp only [pure,D,value,slots,x0,x3,v1,v2,v4,v5] at e12 e14 e15 e24 e45
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,half_pair,
    half_triple,half_four,quartic,inner,vx,vy,pin] at e12 e14 e15 e24 e45
  refine cert03 h1 h2 h4 h5 ?_ ?_ ?_ ?_ ?_
  · linarith only [e12]
  · linarith only [e14]
  · linarith only [e15]
  · linarith only [e24]
  · linarith only [e45]

assert_kernel_only case03

end
end TetraStereo.Clar.Affinity.Batch
