module

public import TetraStereo.Combinatorics.UniversalMolClarStripeData

@[expose] public section

/-! # Contraction of a thin polynomial against real product rows

The stored spinor of a site has coordinates indexed by false and
true, corresponding to polynomial inputs -1 and 1 respectively.
The linear extension on intensities is the local three-point rule.
-/
namespace TetraStereo.Clar.Product
open Finset MvPolynomial Function
open scoped Classical ComplexConjugate
noncomputable section

variable {ι : Type*}

abbrev Row (ι : Type*) := ι → Bool → ℂ
abbrev Values (ι : Type*) := (ι → ℂ) → ℂ

def amp (W : Row ι) : List ι → Values ι → Values ι
  | [], F, x => F x
  | i::l, F, x =>
    W i false * amp W l F (update x i (-1)) + W i true * amp W l F (update x i 1)

def response (W : Row ι) : List ι → (ι → ℂ) → Poly ι →ₗ[ℂ] ℂ
  | [], x => (aeval x).toLinearMap
  | i::l, x =>
    let p := W i false
    let q := W i true
    (p^2-p*q) • response W l (update x i (-1)) +
      (q^2-p*q) • response W l (update x i 1) +
      (4*p*q) • response W l (update x i 0)

variable {F : Values ι} {W : Row ι} {i : ι} {l : List ι} {f g : Poly ι}

theorem amp_affine (h : AffineAt F i) (hi : i ∉ l) : AffineAt (amp W l F) i := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    intro x
    simp only [amp,update_comm hi.1]
    have a := ih hi.2 (update x j (-1))
    have b := ih hi.2 (update x j 1)
    linear_combination W j false * a + W j true * b

theorem rule (p q a b m c d n : ℂ) (h : b+a = 2*m) (k : d+c = 2*n) :
    (p^2-p*q)*(a*c) + (q^2-p*q)*(b*d) + 4*p*q*(m*n) =
      (p*a+q*b)*(p*c+q*d) := by
  have e : (b+a)*(d+c) = 4*(m*n) := by rw [h,k];ring
  linear_combination -p*q*e

theorem bilinear (W : Row ι) (nd : l.Nodup) (x : ι → ℂ) (hf : Thin f) (hg : Thin g) :
    response W l x (f*g) = amp W l (fun y => eval y f) x * amp W l (fun y => eval y g) x := by
  induction l generalizing x with
  | nil =>
    change aeval x (f*g) = eval x f * eval x g
    simp
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    simp only [response,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ih nd.2,amp]
    exact rule _ _ _ _ _ _ _ _ (amp_affine (affine hf i) nd.1 x)
      (amp_affine (affine hg i) nd.1 x)

def IsReal (W : Row ι) := ∀ i b, conj (W i b) = W i b

theorem amp_conj (h : IsReal W) (l : List ι) (x : ι → ℂ) :
    amp W l (fun y => conj (F y)) x = conj (amp W l F x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [amp,ih,map_add,map_mul,h i]

theorem real (h : IsReal W) (l : List ι) (x : ι → ℂ) (hx : ∀ i, conj (x i) = x i) :
    response W l x (bar f) = conj (response W l x f) := by
  induction l generalizing x with
  | nil =>
    simp [response,evalBar hx]
  | cons i l ih =>
    have re (a : ℂ) (ra : conj a = a) (j) : conj (update x i a j) = update x i a j := by
      by_cases t : j = i
      · rw [t,update_self,ra]
      rw [update_of_ne t,hx]
    simp only [response,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,map_add,map_mul,
      map_sub,map_pow,map_ofNat,h i,ih _ (re _ (by simp : conj (-1:ℂ) = -1)),
      ih _ (re _ (by simp : conj (1:ℂ) = 1)),ih _ (re _ (by simp : conj (0:ℂ) = 0))]

assert_kernel_only bilinear
assert_kernel_only real
end
end TetraStereo.Clar.Product
