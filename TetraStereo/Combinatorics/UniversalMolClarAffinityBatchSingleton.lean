module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchAxes

@[expose] public section

/-! # A lone first site cannot leave a simultaneous final batch -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section
variable {u : Rays} {A : Mask} {i j k : Site}

theorem single_false (h : Equal {s₀} u) : False := by
  have e12 := h.next (T := {s₁,s₂}) (by decide)
  have e13 := h.next (T := {s₁,s₃}) (by decide)
  have e14 := h.next (T := {s₁,s₄}) (by decide)
  have e23 := h.next (T := {s₂,s₃}) (by decide)
  have e24 := h.next (T := {s₂,s₄}) (by decide)
  have e34 := h.next (T := {s₃,s₄}) (by decide)
  simp [pure,D,value,slots,s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,
    half_add,half_one,half_pair,half_single,half_triple,inner] at e12 e13 e14 e23 e24 e34
  have t : Ortho (u s₁) (u s₂) (u s₃) := by
    refine ⟨h.unit _,h.unit _,h.unit _,?_,?_,?_⟩
    all_goals
      simp only [s₁,s₂,s₃,inner]
      linarith only [e12,e13,e23]
  have g := t.dot (u s₄) (u s₄)
  rw [h.unit] at g
  have w : coords (u s₁) (u s₂) (u s₃) (u s₄) = nil := by
    simp [coords,nil,inner,s₁,s₂,s₃,s₄]
    exact ⟨by linarith only [e14],by linarith only [e24],by linarith only [e34]⟩
  rw [w] at g
  simp [nil,inner] at g

assert_kernel_only single_false

end
end TetraStereo.Clar.Affinity.Batch
