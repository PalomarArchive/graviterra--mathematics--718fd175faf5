module

public import TetraStereo.Combinatorics.UniversalMolClarLoopPairs

@[expose] public section

/-! # Normalized physical singlets for the phase circle

A spin word uses the original, uncomplemented right bits.
The common factor includes one inverse square root of two per
bond and one inverse square root of 23/8 for the superposition.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Bonds
open scoped Classical ComplexConjugate
noncomputable section
abbrev Position := Sites Site
abbrev State := Clar.Bits Site

def pack : State ≃ Bits × Bits where
  toFun x := (x ∘ Sum.inl,fun j => !(x (.inr j)))
  invFun x := Sum.elim x.1 (fun j => !(x.2 j))
  left_inv x := by funext j; cases j <;> simp
  right_inv x := by simp [Function.comp_def]

def draw (p : Row) (hp : Valid p) := Bonds.bond (asPerm p hp)
def unscaled (u : ℂ) (x : State) :=
  draw P valid.1 x + u * (draw Q valid.2.1 x - draw R valid.2.2 x)

def denominator : ℝ := (2:ℝ)^25 * (23/8)
def normalize : ℂ := (Real.sqrt (23/8) : ℂ)⁻¹
def scalar : ℂ := normalize * Dimer.d ^ 25
def psi (u : ℂ) (x : State) := normalize * unscaled u x
def ensemble (u : ℂ) := vector (psi u)

def atom (p : Row) (x : State) := term (pack x).1 (pack x).2 p
def raw (u : ℂ) (x : State) := amp u (pack x).1 (pack x).2

@[simp] theorem normalize_real : conj normalize = normalize := by simp [normalize]
@[simp] theorem scalar_real : conj scalar = scalar := by simp [scalar]

theorem d_norm : Complex.normSq Dimer.d = 2⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,Dimer.d_real,Dimer.d_sq]
  norm_num

theorem normalize_norm : Complex.normSq normalize = (23/8:ℝ)⁻¹ := by
  rw [normalize,map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num)]

theorem scalar_norm : Complex.normSq scalar = denominator⁻¹ := by
  simp only [scalar,map_mul,map_pow,normalize_norm,d_norm,denominator,mul_inv,inv_pow]
  ring

theorem draw_eq (p : Row) (hp : Valid p) (x : State) :
    draw p hp x = Dimer.d ^ 25 * signed x * atom p x := by
  rw [draw,encoded]
  have e : fits (asPerm p hp) (flipped x) ↔ Fits (pack x).1 (pack x).2 p := Iff.rfl
  simp only [atom,term,e,Site,Fintype.card_fin]

theorem unscaled_eq (u : ℂ) (x : State) :
    unscaled u x = Dimer.d ^ 25 * signed x * raw u x := by
  simp only [unscaled,draw_eq,raw,amp,atom]
  ring

theorem psi_eq (u : ℂ) (x : State) : psi u x = scalar * signed x * raw u x := by
  rw [psi,unscaled_eq,scalar]
  ring

theorem unit_weight (u : ℂ) (x : State) :
    Complex.normSq (psi u x) = denominator⁻¹ * Circle.weight u (pack x) := by
  simp only [psi_eq,map_mul,scalar_norm,sign_sq,mul_one]
  rfl

theorem raw_mass (u : ℂ) (hu : u * conj u = 1) :
    ∑ x, Complex.normSq (raw u x) = denominator :=
  (transport pack (fun x => Complex.normSq (raw u x)) (Circle.weight u)
    (fun _ => rfl)).trans (mass_exact u hu)

theorem normalization (u : ℂ) (hu : u * conj u = 1) :
    (∑ x, Complex.normSq (unscaled u x)) = 23/8 ∧ energy (ensemble u) = 1 := by
  have e : (∑ x, Complex.normSq (unscaled u x)) = 23/8 := by
    simp only [unscaled_eq,map_mul,map_pow,d_norm,sign_sq,mul_one,← mul_sum,raw_mass u hu]
    norm_num [denominator]
  refine ⟨e,?_⟩
  simp only [energy,ensemble,vector,psi,Fintype.sum_unique,map_mul,normalize_norm,← mul_sum,e]
  norm_num

theorem stored_law (u : ℂ) (hu : u * conj u = 1) (x : State) :
    Complex.normSq (psi u x) = born u (pack x) := by
  rw [unit_weight,born,mass_exact u hu,div_eq_inv_mul]
  rfl

theorem same_z (u : ℂ) (hu : u * conj u = 1) : SameZ (ensemble u) (ensemble 1) := by
  intro x
  have h := congrArg Complex.ofReal (show Complex.normSq (psi u x) = Complex.normSq (psi 1 x) by
    rw [stored_law u hu,stored_law 1 (by simp),circle.2.1 u hu])
  simp only [ensemble,vector,Inertia.gram,Fintype.sum_unique,Complex.normSq_eq_conj_mul_self] at h ⊢
  exact h

theorem spins_distinct (u v c : ℂ) (eq : ∀ x, psi u x = c * psi v x) : u = v := by
  apply distinct_rays u v c
  intro z w
  let x := pack.symm (z,w)
  have s : scalar ≠ 0 := mt Complex.normSq_eq_zero.mpr (by rw [scalar_norm];norm_num [denominator])
  have f : signed x ≠ 0 := mt Complex.normSq_eq_zero.mpr (by rw [sign_sq];norm_num)
  have e := eq x
  rw [psi_eq,psi_eq,mul_left_comm c] at e
  have h := mul_left_cancel₀ (mul_ne_zero s f) e
  simpa only [raw,x,Equiv.apply_symm_apply] using h

assert_kernel_only normalization
assert_kernel_only stored_law
assert_kernel_only same_z
assert_kernel_only spins_distinct
end
end TetraStereo.Clar.Circle
