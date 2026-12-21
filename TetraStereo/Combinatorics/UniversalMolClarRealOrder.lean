module

public import TetraStereo.Combinatorics.UniversalMolClarLogical

@[expose] public section

/-! # Sharp order for real pure targets

The competitor may use any finite number of complex components.
A pair of opposite real superpositions gives sharpness at full support.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J U : Type*} [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
  {s : ℕ}

open MvPolynomial in
theorem real_unique {v : Spin J → ℂ} {B : Ens (Spin J) s}
    (hv : RealVec v) (h : ∀ w, RealWord w → table (vector v) w = table B w) :
    gram (vector v) = gram B := by
  have eq (z) (hz : RealTarget.OnGrid z) :
      ∑ j, square (eval z (chart (Quantum.ket B j))) = square (eval z (chart v)) := by
    rw [← read_proj,← grid_iff.mp h z hz,read_vector,form_proj]
  by_cases ne : ∃ x, v x ≠ 0
  · obtain ⟨x,nx⟩ := ne
    have nx' : eval (corner x) (chart v) ≠ 0 := by rwa [chart_corner]
    obtain ⟨c,hc,mass⟩ := RealTarget.recovery (fun j => chart (Quantum.ket B j))
      (chart_thin v) (fun j => chart_thin _) (chart_real hv) eq (in_grid x) nx'
    have prop (y : Spin J) (j : Fin s) : B y j = c j * v y := by
      have e := congrArg (eval (corner y)) (hc j)
      rw [chart_corner,map_mul,eval_C,chart_corner] at e
      exact e
    funext y z
    have e : (∑ j, conj (c j) * c j) = 1 := by
      simpa only [Complex.ofReal_sum,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self]
        using congrArg Complex.ofReal mass
    simp only [gram,vector,Fin.sum_univ_one,prop,map_mul]
    conv_lhs => rw [← one_mul (conj (v y) * v z),← e,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · push Not at ne
    have zero (x : Spin J) (j : Fin s) : B x j = 0 := by
      have e := eq _ (in_grid x)
      simp only [chart_corner,ne,square,zero_mul] at e
      exact RealTarget.zero_terms (fun i => B x i) e j
    funext x y
    simp [gram,vector,ne,zero]

omit [DecidableEq J] in
theorem real_cost (w : Word J) (h : RealWord w) : cost w ≤ 2 * Fintype.card J := by
  rw [local_cost]
  calc
    _ ≤ ∑ _ : J, 2 := by
      apply sum_le_sum
      intro j _
      have n := h j
      cases h' : w j <;> simp_all [price]
    _ = _ := by simp [mul_comm]

def ghz (z : ℂ) (x : Spin J) : ℂ :=
  (if x = (fun _ => false) then 1 else 0) + (if x = (fun _ => true) then z else 0)

omit [DecidableEq J] in
theorem ghz_real (z : ℂ) (h : conj z = z) : RealVec (ghz (J := J) z) := by
  intro x
  simp [ghz,apply_ite (starRingEnd ℂ),h]

theorem ghz_form (z : ℂ) (O : Obs (Spin J)) :
    form (ghz z) (ghz z) O =
      O (fun _ => false) (fun _ => false) + z * O (fun _ => false) (fun _ => true) +
      conj z * O (fun _ => true) (fun _ => false) +
      conj z * z * O (fun _ => true) (fun _ => true) := by
  simp [form,ghz,apply_ite (starRingEnd ℂ),add_mul,mul_add,ite_mul,mul_ite,sum_add_distrib]
  ring

theorem ghz_diff : gram (vector (ghz (J := J) 1)) ≠ gram (vector (ghz (J := J) (-1))) := by
  intro bad
  have e : read (vector (ghz (J := J) 1)) (matrix (fun _ => X)) =
      read (vector (ghz (J := J) (-1))) (matrix (fun _ => X)) := by rw [read,read,bad]
  rw [read_vector,read_vector,ghz_form,ghz_form] at e
  simp [matrix,tens,pauli,entry] at e
  apply (by norm_num : (4 : ℂ) ≠ 0)
  linear_combination e

theorem ghz_same (w : Word J) (h : cost w < 2 * Fintype.card J) :
    table (vector (ghz 1)) w = table (vector (ghz (-1))) w := by
  obtain ⟨i,hi⟩ : ∃ i, w i = one := by
    by_contra! no
    have full : (univ.filter fun i => w i ≠ one) = univ :=
      filter_true_of_mem fun j _ => no j
    rw [cost,full,card_univ] at h
    omega
  have zero (b : Bool) : matrix w (fun _ => b) (fun _ => !b) = 0 := by
    apply prod_eq_zero (mem_univ i)
    cases b <;> simp [pauli,entry,hi]
  simp [table,read_vector,ghz_form,show matrix w (fun _ => false) (fun _ => true) = 0
    from zero false,show matrix w (fun _ => true) (fun _ => false) = 0 from zero true]

variable {V : Code Bool (Spin U)}

theorem real_upper {v : Spin J → ℂ} (hv : RealVec v) (h : Reach V) (g : Cheap V)
    (B : Ens (Spin J) s)
    (eq : Through (2 * Fintype.card J) (encode (power J V) (vector v)) (encode (power J V) B)) :
    gram (vector v) = gram B :=
  real_unique hv fun w hw => (through_iff h g).mp eq w (real_cost w hw)

theorem real_lower (hj : 1 ≤ Fintype.card J) {c : ℂ} (o : Ortho V c)
    (h : Reach V) (g : Cheap V) :
    ∃ v w : Spin J → ℂ, RealVec v ∧ RealVec w ∧
      let A := encode (power J V) (vector v)
      let B := encode (power J V) (vector w)
      read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧
        Through (2 * Fintype.card J - 1) A B := by
  let X := vector (ghz (J := J) 1)
  let W := vector (ghz (J := J) (-1))
  have diff := mt (faithful (ortho_power o) X W).mp ghz_diff
  have same : Through (2 * Fintype.card J - 1) (encode (power J V) X)
      (encode (power J V) W) :=
    (through_iff h g).mpr fun w ht => ghz_same w (by omega)
  have mass := same (fun _ => fun _ => one) (by simp)
  rw [zero_measure] at mass
  obtain ⟨b,hb,bx,bw,bne⟩ := normalize_two _ _ mass diff
  refine ⟨fun x => b * ghz 1 x,fun x => b * ghz (-1) x,?_,?_,?_⟩
  · intro x
    rw [map_mul,hb,ghz_real 1 (by simp) x]
  · intro x
    rw [map_mul,hb,ghz_real (-1) (by simp) x]
  · let A := encode (power J V) (scale b X)
    let B := encode (power J V) (scale b W)
    change read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧
      Through (2 * Fintype.card J - 1) A B
    unfold A B
    rw [encode_scale,encode_scale]
    refine ⟨bx,bw,bne,fun w l => ?_⟩
    rw [read_scale,read_scale,same w l]

assert_kernel_only real_unique
assert_kernel_only real_upper
assert_kernel_only real_lower
end
end TetraStereo.Clar.Quantum
