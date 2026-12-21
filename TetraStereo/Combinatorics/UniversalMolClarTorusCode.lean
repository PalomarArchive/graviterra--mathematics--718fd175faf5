module

public import TetraStereo.Combinatorics.UniversalMolClarTorusGraph
public import TetraStereo.Combinatorics.UniversalMolClarLoopStates

@[expose] public section

/-! # An orthonormal, disjoint-support product family

On each block use the P drawing and the normalized difference of Q and
R. The stored coincidence identity makes their supports disjoint in the
actual spin basis.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {h : ℕ}

def slice (x : State h) (j : Fin h) : Circle.State :=
  Sum.elim (fun i => x (.inl (j,i))) (fun i => x (.inr (j,i)))

def separateBlocks (h : ℕ) : State h ≃ (Fin h → Circle.State) where
  toFun := slice
  invFun a := Sum.elim (fun i => a i.1 (.inl i.2)) (fun i => a i.1 (.inr i.2))
  left_inv x := by funext j;cases j <;> rfl
  right_inv a := by funext j i;cases i <;> rfl

def unitV : ℂ := (Real.sqrt (15/8) : ℂ)⁻¹

def localKet (s : Bool) (x : Circle.State) : ℂ :=
  if s then unitV * (Circle.draw Circle.Q Circle.valid.2.1 x -
      Circle.draw Circle.R Circle.valid.2.2 x)
  else Circle.draw Circle.P Circle.valid.1 x

def code (s : Label h) (x : State h) : ℂ :=
  ∏ j, localKet (s j) (slice x j)

theorem norm_unitV : Complex.normSq unitV = (15/8:ℝ)⁻¹ := by
  rw [unitV,map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num)]

theorem unitV_ne : unitV ≠ 0 := by
  intro e
  have k := norm_unitV
  rw [e] at k
  norm_num at k

theorem draw_real (p : Circle.Row) (t : Circle.Valid p) (x : Circle.State) :
    conj (Circle.draw p t x) = Circle.draw p t x := by
  rw [Circle.draw_eq,map_mul,map_mul,map_pow,Quantum.Dimer.d_real,Bonds.sign_real]
  unfold Circle.atom Circle.term
  split <;> simp

theorem local_real (s : Bool) (x : Circle.State) : conj (localKet s x) = localKet s x := by
  cases s <;> simp [localKet,unitV,draw_real]

theorem local_zero (x : Circle.State)
    (n : Circle.draw Circle.P Circle.valid.1 x ≠ 0) :
    Circle.draw Circle.Q Circle.valid.2.1 x = Circle.draw Circle.R Circle.valid.2.2 x := by
  rw [Circle.draw_eq,Circle.atom,Circle.term] at n
  have a : Circle.Fits (Circle.pack x).1 (Circle.pack x).2 Circle.P := by
    by_contra p
    exact n (by rw [ite_eq_right p,mul_zero])
  simp only [Circle.draw_eq,Circle.atom,Circle.term,Circle.coincident a]

theorem local_disjoint {s t : Bool} (n : s ≠ t) (x : Circle.State) :
    localKet s x * localKet t x = 0 := by
  by_cases m : Circle.draw Circle.P Circle.valid.1 x = 0
  · cases s <;> cases t <;> simp_all [localKet]
  have q := local_zero x m
  cases s <;> cases t <;> simp_all [localKet]

theorem draw_norm (p : Circle.Row) (t : Circle.Valid p) :
    ∑ x, Complex.normSq (Circle.draw p t x) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← Bonds.bond_norm (Circle.asPerm p t),Quantum.form_eye]
  exact sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self

theorem residual_norm :
    ∑ x, Complex.normSq (Circle.draw Circle.Q Circle.valid.2.1 x -
      Circle.draw Circle.R Circle.valid.2.2 x) = 15/8 := by
  have t (x : Circle.State) : Complex.normSq (Circle.unscaled 1 x) =
      Complex.normSq (Circle.draw Circle.P Circle.valid.1 x) +
      Complex.normSq (Circle.draw Circle.Q Circle.valid.2.1 x -
        Circle.draw Circle.R Circle.valid.2.2 x) := by
    unfold Circle.unscaled
    rw [one_mul]
    by_cases k : Circle.draw Circle.P Circle.valid.1 x = 0
    · simp [k]
    · simp [local_zero x k]
  have m := (Circle.normalization 1 (by simp)).1
  simp only [t,sum_add_distrib,draw_norm] at m
  linarith

theorem local_norm (s : Bool) : ∑ x, Complex.normSq (localKet s x) = 1 := by
  cases s
  · exact draw_norm _ _
  simp only [localKet,ite_true,map_mul,← mul_sum,norm_unitV,residual_norm]
  norm_num

theorem code_real (s : Label h) (x : State h) : conj (code s x) = code s x := by
  simp [code,map_prod,local_real]

theorem code_disjoint {s t : Label h} (n : s ≠ t) (x : State h) :
    code s x * code t x = 0 := by
  obtain ⟨j,e⟩ := Function.ne_iff.mp n
  rw [code,code,← prod_mul_distrib]
  exact prod_eq_zero (mem_univ j) (local_disjoint e _)

theorem code_norm (s : Label h) : ∑ x, Complex.normSq (code s x) = 1 := by
  rw [← Equiv.sum_comp (separateBlocks h).symm]
  have t (a : Fin h → Circle.State) : slice ((separateBlocks h).symm a) = a :=
    (separateBlocks h).apply_symm_apply a
  simp only [code,t,map_prod]
  rw [← Fintype.prod_sum (fun j x => Complex.normSq (localKet (s j) x))]
  simp [local_norm]

assert_kernel_only residual_norm
assert_kernel_only code_real
assert_kernel_only code_disjoint
assert_kernel_only code_norm
end
end TetraStereo.Clar.Torus
