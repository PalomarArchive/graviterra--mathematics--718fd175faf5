module

public import TetraStereo.Combinatorics.UniversalMolClarStripeInverse

@[expose] public section

/-! # A linear model for every physical outcome on a mixed target

Each normalized intensity represents an ensemble in the allowed
span. Its polynomial specifies all local X/Z statistics, but need
not specify the underlying density operator.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
universe u
variable {I : Type u} {E : I → I → Prop} {J : Type*} [Fintype J]

def sample (y : Sites I → ℂ) : Poly (Sites I) →ₗ[ℝ] ℝ where
  toFun f := (eval y f).re
  map_add' f g := by simp
  map_smul' r f := by
    change (eval y (r • f)).re = r * (eval y f).re
    rw [←Complex.coe_smul,smul_eq_C_mul,map_mul,eval_C]
    simp

def read : List (Sites I) → (Sites I → ℂ) → Poly (Sites I) →ₗ[ℝ] ℝ
  | [], y => sample y
  | i::l, y =>
      (2⁻¹ : ℝ) • (read l (Function.update y i 1) + read l (Function.update y i (-1))) -
      read l (Function.update y i 0)

def raw (A : J → Poly (Sites I)) := intensity (fun _ => 1) A

theorem raw_eval (A : J → Poly (Sites I)) (y : Sites I → ℂ) (hy : ∀ i, conj (y i) = y i) :
    eval y (raw A) = (∑ j, Complex.normSq (eval y (A j)) : ℝ) := by
  rw [raw,real_eval _ _ hy,Complex.ofReal_sum]
  simp [response,minus,square,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem read_raw {A : J → Poly (Sites I)} (thin : ∀ j, Thin (A j))
    (l : List (Sites I)) (hl : l.Nodup) (y : Sites I → ℂ) (hy : ∀ i, conj (y i) = y i) :
    read l y (raw A) = ∑ j, Complex.normSq (minus l (fun z => eval z (A j)) y) := by
  have aux : read l y (raw A) = (response (fun _ => 1) A l y).re := by
    induction l generalizing y with
    | nil => exact congrArg Complex.re (real_eval _ _ hy)
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      have up (v : ℂ) (h : conj v = v) (k) :
          conj (Function.update y i v k) = Function.update y i v k := by
        by_cases e : k = i
        · rwa [e,Function.update_self]
        · rw [Function.update_of_ne e,hy]
      rw [read,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
          ih hl.2 _ (up 1 (by simp)),ih hl.2 _ (up (-1) (by simp)),
          ih hl.2 _ (up 0 (by simp)),response_step _ thin i l hl.1 y]
      simp [div_eq_mul_inv,mul_comm]
  rw [aux]
  have sq (v : ℂ) : square v = Complex.normSq v := by
    rw [square,Complex.normSq_eq_conj_mul_self,mul_comm]
  simp [response,sq,←Complex.ofReal_sum]

variable [Fintype I] {f g : Poly (Sites I)}
structure Event (I : Type u) where
  y : Sites I → ℂ
  grid : ∀ i, y i ∈ Clar.grid
  neg : List (Sites I)
  nd : neg.Nodup
  valid : ∀ i ∈ neg, y i = 0

def Event.probability (w : Event I) : Poly (Sites I) →ₗ[ℝ] ℝ :=
  ((2:ℝ) ^ (univ.filter fun i => w.y i = 0).card) • read w.neg w.y

theorem Event.ensemble (w : Event I) {A : J → Poly (Sites I)} (t : ∀ j, Thin (A j)) :
    w.probability (raw A) = 2 ^ (univ.filter fun i => w.y i = 0).card *
      ∑ j, Complex.normSq (minus w.neg (fun z => eval z (A j)) w.y) := by
  rw [probability,LinearMap.smul_apply,smul_eq_mul,read_raw t _ w.nd _ (realGrid w.grid)]

theorem raw_mass (A : J → Poly (Sites I)) : traceZ (raw A) = (∑ j, total (A j) : ℝ) := by
  unfold traceZ total
  simp only [raw_eval _ _ (realGrid (point_grid _)),Complex.ofReal_sum]
  rw [sum_comm]

def PhysicalData (E : I → I → Prop) (f : Poly (Sites I)) :=
  ∃ (J : Type u) (_ : Fintype J) (A : J → Poly (Sites I)), (∀ j, BondSpace E (A j)) ∧
    (∑ j, total (A j)) = 1 ∧ f = raw A

theorem PhysicalData.generated (h : PhysicalData E f) : Generated E f := by
  obtain ⟨J,_,A,m,_,rfl⟩ := h
  exact in_span _ m

theorem PhysicalData.trace (h : PhysicalData E f) : traceZ f = 1 := by
  obtain ⟨J,_,A,_,k,rfl⟩ := h
  rw [raw_mass,k,Complex.ofReal_one]

theorem PhysicalData.re (h : PhysicalData E f) (y : Sites I → ℂ)
    (hy : ∀ i, y i ∈ grid) : ((eval y f).re : ℂ) = eval y f := by
  obtain ⟨J,_,A,_,_,rfl⟩ := h
  rw [raw_eval A y (realGrid hy),Complex.ofReal_re]

def event (c : Chart E) (d : Double E) : Event I :=
  ⟨probe c d,is_grid c d,[],by simp,by simp⟩

theorem positive_iff (hf : PhysicalData E f) (hg : PhysicalData E g) (w : Event I)
    (h : w.neg = []) :
    w.probability f = w.probability g ↔ eval w.y f = eval w.y g := by
  simp only [Event.probability,h,LinearMap.smul_apply,smul_eq_mul,read]
  rw [mul_right_inj' (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))]
  change (eval w.y f).re = (eval w.y g).re ↔ _
  rw [←Complex.ofReal_inj,hf.re _ w.grid,hg.re _ w.grid]

theorem statistics (c : Chart E) (hf : PhysicalData E f) (hg : PhysicalData E g) :
    (∀ w : Event I, w.probability f = w.probability g) ↔ f = g := by
  refine ⟨fun h => recover c hf.generated hg.generated (fun d => ?_),by rintro rfl _;rfl⟩
  exact (positive_iff hf hg (event c d) rfl).mp (h _)

assert_kernel_only Event.ensemble
assert_kernel_only statistics
end
end TetraStereo.Clar.Stripe
