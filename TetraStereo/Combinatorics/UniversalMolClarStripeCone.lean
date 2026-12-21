module

public import TetraStereo.Combinatorics.UniversalMolClarStripeData

@[expose] public section

/-! # Every real combination of doubles is a difference of ensembles -/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] {E : I → I → Prop} {J K : Type u}
  [Fintype J] [Fintype K] {A : J → Poly (Sites I)} {B : K → Poly (Sites I)}

def model (E : I → I → Prop) : (Double E → ℝ) →ₗ[ℝ] Poly (Sites I) where
  toFun a := ∑ d, a d • column d
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' r a := by simp [smul_sum,smul_smul]

theorem model_eq (a : Double E → ℝ) :
    model E a = combination (fun d => (a d : ℂ)) := by
  simp [model,combination,←Complex.coe_smul,smul_eq_C_mul]

theorem faithful (c : Chart E) {a : Double E → ℝ} (z : model E a = 0) : a = 0 := by
  rw [model_eq] at z
  funext d
  exact Complex.ofReal_eq_zero.mp (independent c z d)

def packet (d : Double E) (r : ℝ) :=
  dimer (pair d).1 + C (r : ℂ) * dimer (pair d).2

theorem packet_in (d : Double E) (r : ℝ) : BondSpace E (packet d r) :=
  .add (.atom ⟨_,d.property.choose_spec.1,rfl⟩)
    (.scale _ (.atom ⟨_,d.property.choose_spec.2.1,rfl⟩))

theorem polarize (d : Double E) (r : ℝ) :
    normSq (packet d (r/4)) - normSq (packet d (-r/4)) = C (r:ℂ) * column d := by
  have cu : C ((r:ℂ)/4) * 4 = (C (r:ℂ) : Poly (Sites I)) := by
    rw [←show C (4:ℂ) = (4:Poly (Sites I)) from map_ofNat _ _,←map_mul,div_mul_cancel₀ _ (by norm_num)]
  have bc (w : ℝ) : bar (C (w:ℂ) : Poly (Sites I)) = C (w:ℂ) := by simp [bar]
  simp only [normSq,packet,map_mul,map_add,bc,bar_dimer,column]
  simp only [Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_neg,neg_div,map_neg]
  linear_combination (dimer (pair d).1 * dimer (pair d).2) * cu

theorem realize (a : Double E → ℝ) :
    ∃ A B : Double E → Poly (Sites I), (∀ d, BondSpace E (A d)) ∧
      (∀ d, BondSpace E (B d)) ∧ model E a = raw A - raw B := by
  refine ⟨fun d => packet d (a d/4),fun d => packet d (-a d/4),
    fun _ => packet_in _ _,fun _ => packet_in _ _,?_⟩
  simp only [model_eq,combination,raw,intensity,map_one,one_mul,←sum_sub_distrib,polarize]

def trace : Poly (Sites I) →ₗ[ℝ] ℝ := ∑ z : Bits I, sample (pt z)

theorem trace_eq (p : Poly (Sites I)) : trace p = (traceZ p).re := by
  simp [trace,LinearMap.sum_apply,sample,traceZ]

theorem trace_raw (A : J → Poly (Sites I)) : trace (raw A) = ∑ j, total (A j) := by
  rw [trace_eq,raw_mass,Complex.ofReal_re]

theorem nonnegative (A : J → Poly (Sites I)) : 0 ≤ trace (raw A) := by
  rw [trace_raw]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem empty (h : ∀ j, BondSpace E (A j)) (z : trace (raw A) = 0) : raw A = 0 := by
  rw [trace_raw,sum_eq_zero_iff_of_nonneg (fun j _ => show 0 ≤ total (A j) from
    sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at z
  have zero (j : J) : A j = 0 := by
    by_contra n
    exact (total_pos (Columns.thin (h j)) n).ne' (z j (mem_univ _))
  simp [raw,intensity,normSq,zero]

theorem normalize (h : ∀ j, BondSpace E (A j)) (z : trace (raw A) ≠ 0) :
    PhysicalData E ((trace (raw A))⁻¹ • raw A) := by
  let r := Real.sqrt ((trace (raw A))⁻¹)
  let V (j) := C (r:ℂ) * A j
  have sq : r*r = (trace (raw A))⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (nonnegative A))
  have eq : (trace (raw A))⁻¹ • raw A = raw V := by
    have bc : bar (C (r:ℂ) : Poly (Sites I)) = C (r:ℂ) := by simp [bar]
    rw [←sq,←Complex.coe_smul,smul_eq_C_mul]
    simp only [raw,intensity,normSq,V,map_one,one_mul,map_mul,bc,Complex.ofReal_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨J,inferInstance,V,fun j => .scale _ (h j),?_,eq⟩
  rw [←trace_raw,←eq,map_smul,smul_eq_mul,inv_mul_cancel₀ z]

assert_kernel_only faithful
assert_kernel_only realize
assert_kernel_only normalize
end
end TetraStereo.Clar.Stripe
