module

public import TetraStereo.Combinatorics.UniversalMolClarTransfer
public import TetraStereo.Combinatorics.UniversalMolClarReal

@[expose] public section

/-! # Logical real probes and multiaffine polynomials

The chart is bijective on multiaffine polynomials. Its binary corners
are the individual amplitudes, and the grid tests determine exactly
the tensor span of the local symmetric matrices, even for mixtures.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {r s : ℕ}
def corner (x : Spin J) : J → ℂ := fun i => if x i then 1 else -1

omit [Fintype J] [DecidableEq J] in
theorem in_grid (x : Spin J) : RealTarget.OnGrid (corner x) := by
  intro j
  cases h : x j <;> simp [corner,h,grid]

def slot (b : Bool) (z : ℂ) : ℂ := (1 + (if b then 1 else -1) * z) / 2
def proj (z : ℂ) : Obs Bool := fun b d => conj (slot b z) * slot d z

open MvPolynomial in
def chart (v : Spin J → ℂ) : Poly J :=
  ∑ x, C (v x) * ∏ j, (C (2⁻¹ : ℂ) * (1 + C (if x j then 1 else -1) * X j))

open MvPolynomial in
theorem chart_thin (v : Spin J → ℂ) : Thin (chart v) := by
  intro i
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun x _ =>
    (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_))
  have le (j : J) :
      degreeOf i (C (2⁻¹ : ℂ) * (1 + C (if x j then 1 else -1) * X j)) ≤
        if i = j then 1 else 0 := by
    apply (degreeOf_C_mul_le ..).trans
    apply (degreeOf_add_le ..).trans
    rw [degreeOf_one]
    apply max_le (Nat.zero_le _)
    exact (degreeOf_C_mul_le ..).trans (by rw [degreeOf_X])
  exact (sum_le_sum fun j _ => le j).trans (by simp)

open MvPolynomial in
theorem chart_eval (v : Spin J → ℂ) (z : J → ℂ) :
    eval z (chart v) = ∑ x, v x * ∏ j, slot (x j) (z j) := by
  simp only [chart,map_sum,map_prod,map_add,map_mul,eval_C,map_one,eval_X,slot,
    div_eq_mul_inv,mul_comm (2⁻¹ : ℂ)]

open MvPolynomial in
theorem chart_corner (v : Spin J → ℂ) (x : Spin J) : eval (corner x) (chart v) = v x := by
  rw [chart_eval,sum_eq_single_of_mem x (mem_univ _)]
  · have one (j) : slot (x j) (corner x j) = 1 := by
      cases h : x j <;> norm_num [corner,h,slot]
    simp [one]
  · intro y _ ne
    obtain ⟨j,nj⟩ := Function.ne_iff.mp ne
    have van : slot (y j) (corner x j) = 0 := by
      cases h : x j <;> cases g : y j <;> simp_all [corner,slot]
    rw [prod_eq_zero (mem_univ j) van,mul_zero]

theorem chart_inj : Function.Injective (chart (J := J)) := by
  intro a b e
  funext x
  rw [← chart_corner a x,← chart_corner b x,e]

open MvPolynomial in
theorem chart_onto {p : Poly J} (h : Thin p) :
    chart (fun x => eval (corner x) p) = p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {-1,1})
  · intro i
    have hc : ({-1,1} : Finset ℂ).card = 2 := by simp [show (-1 : ℂ) ≠ 1 by norm_num]
    rw [hc]
    exact lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (Nat.lt_succ_of_le (max_le (chart_thin _ i) (h i)))
  · intro y hy
    let x : Spin J := fun i => decide (y i = 1)
    have e : y = corner x := by
      funext i
      have hi := hy i
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with h|h <;> norm_num [corner,x,h]
    rw [e,map_sub,chart_corner,sub_self]

def RealVec {H : Type*} (v : H → ℂ) := ∀ x, conj (v x) = v x

theorem chart_real {v : Spin J → ℂ} (h : RealVec v) : bar (chart v) = chart v := by
  rw [← chart_onto (p := bar (chart v)) (fun i => by rw [degBar];exact chart_thin v i)]
  congr 1
  funext x
  rw [evalBar (realGrid (in_grid x)),chart_corner,h]

open MvPolynomial in
theorem form_proj (v : Spin J → ℂ) (z : J → ℂ) :
    form v v (tens (proj ∘ z)) = square (eval z (chart v)) := by
  rw [chart_eval,square,mul_comm _ (conj _)]
  simp only [form,tens,Function.comp_apply,proj,map_sum,map_mul,map_prod,sum_mul,mul_sum,
    prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open MvPolynomial in
theorem read_proj (A : Ens (Spin J) r) (z : J → ℂ) :
    read A (tens (proj ∘ z)) = ∑ j, square (eval z (chart (Quantum.ket A j))) := by
  simp only [read_sum,form_proj]

def Sym (M : Obs Bool) := M false true = M true false
def SymmetricTests (M : Obs Bool) := ∃ a, a ≠ Letter.Y ∧ M = pauli a

open Letter in
theorem sym_span {M : Obs Bool} (h : Sym M) : Span SymmetricTests M := by
  have e : M = scaled ((M false false + M true true) / 2) (pauli one) +
      scaled (M false true) (pauli X) + scaled ((M false false - M true true) / 2) (pauli Z) := by
    funext i j
    unfold Sym at h
    cases i <;> cases j <;> simp [scaled,pauli,entry,eye,sign,h] <;> ring
  rw [e]
  exact .add (.add (.smul _ (.atom ⟨_,by decide,rfl⟩)) (.smul _ (.atom ⟨_,by decide,rfl⟩)))
    (.smul _ (.atom ⟨_,by decide,rfl⟩))

theorem proj_span {M : Obs Bool} (h : Sym M) :
    Span (fun O => ∃ z ∈ grid, O = proj z) M := by
  have e : M = scaled (M false false - M false true) (proj (-1)) +
      scaled (4*M false true) (proj 0) + scaled (M true true - M false true) (proj 1) := by
    funext i j
    unfold Sym at h
    cases i <;> cases j <;> norm_num [scaled,proj,slot,h,map_ofNat] <;> ring
  rw [e]
  exact .add (.add (.smul _ (.atom ⟨-1,by simp [grid],rfl⟩))
    (.smul _ (.atom ⟨0,by simp [grid],rfl⟩))) (.smul _ (.atom ⟨1,by simp [grid],rfl⟩))

theorem sym_eq {A : Ens (Spin J) r} {B : Ens (Spin J) s}
    (h : ∀ w, RealWord w → table A w = table B w) (M : J → Obs Bool)
    (hm : ∀ j, Sym (M j)) : read A (tens M) = read B (tens M) := by
  apply Span.equal (tens_span M (P := fun _ => SymmetricTests) (fun j => sym_span (hm j)))
  rintro _ ⟨N,hN,rfl⟩
  unfold SymmetricTests at hN
  choose a ha using hN
  have em : N = pauli ∘ a := funext fun j => (ha j).2
  rw [em]
  exact (moments A a).symm.trans
    ((congrArg Complex.ofReal (h a (fun j => (ha j).1))).trans (moments B a))

theorem grid_iff {A : Ens (Spin J) r} {B : Ens (Spin J) s} :
    (∀ w, RealWord w → table A w = table B w) ↔
    ∀ z, RealTarget.OnGrid z → read A (tens (proj ∘ z)) = read B (tens (proj ∘ z)) := by
  constructor
  · intro h z hz
    apply sym_eq h
    intro i
    simp [Sym,proj,slot,realGrid hz i,map_ofNat,mul_comm]
  · intro h w hw
    apply Complex.ofReal_injective
    rw [moments,moments]
    have sy (j : J) : Sym (pauli (w j)) := by
      have ne := hw j
      cases e : w j <;> simp_all [Sym,pauli,entry]
    apply Span.equal (tens_span (pauli ∘ w) (P := fun _ O => ∃ z ∈ grid, O = proj z)
      (fun j => proj_span (sy j)))
    rintro _ ⟨N,hN,rfl⟩
    choose z hz using hN
    rw [show N = proj ∘ z from funext fun j => (hz j).2]
    exact h z fun j => (hz j).1

assert_kernel_only chart_onto
assert_kernel_only grid_iff

end
end TetraStereo.Clar.Quantum
