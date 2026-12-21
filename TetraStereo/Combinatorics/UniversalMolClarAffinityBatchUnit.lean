module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchLab

@[expose] public section

/-! # Normalizing each nonzero local effect to a unit direction -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def mark (u : Dir) := (1 : Mat) + S u
def vx : Dir := ⟨1,0,0⟩
def vy : Dir := ⟨0,1,0⟩
def vz : Dir := ⟨0,0,1⟩
def nil : Dir := ⟨0,0,0⟩

def column (i : Site) (a : Bra) := if isLeft i then mirror a else a

def ray (i : Site) (a : Bra) :=
  if weight a = 0 then vx else direction (column i a)

theorem w_column (i : Site) (a : Bra) : weight (column i a) = weight a := by
  unfold column
  split <;> simp [weight,mirror]

theorem ray_unit (i : Site) (a : Bra) : inner (ray i a) (ray i a) = 1 := by
  unfold ray
  split
  · simp [vx,inner]
  next e =>
    have h := weighted (column i a)
    rw [w_column] at h
    exact mul_left_cancel₀ e (h.trans (mul_one _).symm)

theorem scale_spin (a : Bra) : weight a • S (direction a) = S (raw a) := by
  ext i j
  apply Complex.ext <;> cases i <;> cases j <;>
    simp [S,Complex.real_smul,(scales a).1,(scales a).2.1,(scales a).2.2]

theorem ket_raw (a : Bra) : ket a = weight a • (1 : Mat) + S (raw a) := by
  ext i j
  apply Complex.ext <;> cases i <;> cases j <;>
    simp [ket,rank,S,Complex.real_smul,weight,raw,Complex.normSq_apply] <;> ring

theorem point_mark (i : Site) (a : Bra) : point i a = weight a • mark (ray i a) := by
  have e : point i a = ket (column i a) := by unfold point column; split <;> rfl
  rw [e,ket_raw,←scale_spin,w_column]
  unfold ray
  split
  · next h => simp [h]
  simp only [mark,smul_add]

theorem mark_nil : mark nil = 1 := by
  have h : S nil = 0 := by ext i j; cases i <;> cases j <;> simp [S,nil]
  rw [mark,h,add_zero]

assert_kernel_only point_mark

end
end TetraStereo.Clar.Affinity.Batch
