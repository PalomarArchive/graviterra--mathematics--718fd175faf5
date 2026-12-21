module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenAnalysis
public import TetraStereo.Combinatorics.UniversalMolClarMirrorUnitary

@[expose] public section

/-! # Physical spin bases and the stored Bell gauge -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {I Z : Type*} {F : Sites I → Z → Bra}

def row (F : Sites I → Z → Bra) (z : Sites I → Z) : Product.Row (Sites I) :=
  fun i => F i (z i)

def gauge (F : Sites I → Z → Bra) : Sites I → Z → Bra :=
  Sum.elim (fun i z b => if b then -F (.inl i) z b else F (.inl i) z b)
    (fun i z b => F (.inr i) z (!b))

theorem gauge_row (F : Sites I → Z → Bra) (z : Sites I → Z) :
    row (gauge F) z = Product.lab (row F z) := by
  funext i b
  cases i <;> cases b <;> simp [row,gauge,Product.lab]

@[simp] theorem gauge_gauge (F : Sites I → Z → Bra) : gauge (gauge F) = F := by
  funext i z b
  cases i <;> cases b <;> simp [gauge]

theorem gauge_frame [Fintype Z] (f : ∀ i, Frame (F i)) : ∀ i, Frame (gauge F i) := by
  rintro (i|i)
  · exact (f (.inl i)).sign
  exact (f (.inr i)).swap

def rows (W : Bits I → Product.Row (Sites I)) (i : Sites I) (z : Bool) : Bra :=
  W (fun _ => z) i

theorem rows_row {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W) :
    row (rows W) = W := by
  exact funext fun z => funext fun i => (h.1 z i).symm

theorem rows_unit {W : Bits I → Product.Row (Sites I)} (h : Product.Basis W) (i : Sites I) :
    Frame (rows W i) ∧ Balanced (rows W i) := by
  let A := rows W i
  have a : Mirror.Unitary A := by
    funext x y
    by_cases xy : x = y <;>
      simpa only [A,rows,compose,lift,Mirror.star,eye,eq_comm,mul_comm,xy,↓reduceIte] using h.2 i y x
  have hA : Frame A := by
    intro x y
    by_cases xy : x = y <;>
      simpa only [compose,lift,Mirror.star,eye,xy,↓reduceIte] using congrFun (congrFun a.rev x) y
  refine ⟨hA,hA.balanced (fun b => ?_)⟩
  have n : ∑ x, Complex.normSq (A b x) = 1 := by
    apply Complex.ofReal_injective
    simpa only [A,rows,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one,ite_true] using h.2 i b b
  unfold Affinity.weight
  rw [Fintype.sum_bool,add_comm] at n
  rw [n]

variable [Fintype I]

theorem observed_dot (F : Sites I → Z → Bra) (v : Bits I → ℂ) (z) :
    observed F v z = Product.dot (row F z) v := rfl

theorem observed_bond (F : Sites I → Z → Bra) (p : Equiv.Perm I) (z) :
    observed (gauge F) (Bonds.bond p) z =
      Dimer.d ^ Fintype.card I * Product.amplitude (row F z) p := by
  rw [observed_dot,gauge_row,Product.lab_bond]

assert_kernel_only rows_unit
assert_kernel_only observed_bond

end
end TetraStereo.Clar.Hidden
