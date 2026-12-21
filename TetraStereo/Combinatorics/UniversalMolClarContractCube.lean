module

public import TetraStereo.Combinatorics.UniversalMolClarContract

@[expose] public section

/-! # The product-row contraction is an ordinary tensor inner product -/
namespace TetraStereo.Clar.Product
open Finset MvPolynomial Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {W : Row (Sites I)} {l : List (Sites I)} {i : Sites I}

def mask (W : Row (Sites I)) (l : List (Sites I)) (x y : Bits I) :=
  ∏ j, if j ∈ l then W j (y j) else (if y j = x j then 1 else 0)

theorem step (hi : i ∉ l) (x y : Bits I) :
    W i false * mask W l (update x i false) y + W i true * mask W l (update x i true) y =
    mask W (i::l) x y := by
  let a := ∏ j ∈ univ.erase i, if j ∈ l then W j (y j) else (if y j = x j then 1 else 0)
  have left (b) : mask W l (update x i b) y = (if y i = b then 1 else 0) * a := by
    rw [mask,←mul_prod_erase _ _ (mem_univ i),ite_eq_right hi,update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  have right : mask W (i::l) x y = W i (y i) * a := by
    rw [mask,←mul_prod_erase _ _ (mem_univ i),ite_eq_left (List.mem_cons.mpr (.inl rfl))]
    congr 1
    exact prod_congr rfl fun j hj => by simp [List.mem_cons,(mem_erase.mp hj).1]
  rw [left,left,right]
  cases y i <;> simp

theorem cube (W : Row (Sites I)) (nd : l.Nodup) (F : Values (Sites I)) (x : Bits I) :
    amp W l F (pt x) = ∑ y, mask W l x y * F (pt y) := by
  induction l generalizing x with
  | nil =>
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp [mask,amp]
    intro y _ ne
    obtain ⟨j,t⟩ := Function.ne_iff.mp ne
    have nil : mask W [] x y = 0 := prod_eq_zero (mem_univ j) (by simp [t])
    rw [nil,zero_mul]
  | cons i l ih =>
    have rep (b) : @update (Sites I) (fun _ => ℂ) (fun a b => Classical.propDecidable (a = b)) (pt x) i (if b then 1 else -1) = pt (update x i b) := by
      rw [Subsingleton.elim (α := DecidableEq (Sites I)) (fun a b => Classical.propDecidable (a = b)) inferInstance]
      funext j
      by_cases e : j = i
      · subst j;rw [update_self,pt,update_self]
      simp [pt,e]
    rw [List.nodup_cons] at nd
    have m : @update (Sites I) (fun _ => ℂ) (fun a b => Classical.propDecidable (a = b)) (pt x) i (-1) = pt (update x i false) := rep false
    have p : @update (Sites I) (fun _ => ℂ) (fun a b => Classical.propDecidable (a = b)) (pt x) i 1 = pt (update x i true) := rep true
    rw [amp,m,p,ih nd.2,ih nd.2,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [←mul_assoc,←mul_assoc,←add_mul,step nd.1]

def dot (W : Row (Sites I)) (f : Bits I → ℂ) :=
  ∑ y, (∏ i, W i (y i)) * f y

def intensity (W : Row (Sites I)) : Poly (Sites I) →ₗ[ℂ] ℂ :=
  response W univ.toList (pt (fun _ => false))

theorem tensor (W : Row (Sites I)) (F : Values (Sites I)) (x : Bits I)
    (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    amp W l F (pt x) = dot W (fun z => F (pt z)) := by
  rw [cube W nd]
  simp only [mask,full,ite_true,dot]

theorem cross (W : Row (Sites I)) {p q : Poly (Sites I)} (hp : Thin p) (hq : Thin q) :
    intensity W (p*q) = dot W (fun z => eval (pt z) p) * dot W (fun z => eval (pt z) q) := by
  rw [intensity,bilinear W (nodup_toList _) _ hp hq,
    tensor _ _ _ (nodup_toList _) (by simp),tensor _ _ _ (nodup_toList _) (by simp)]

assert_kernel_only tensor
assert_kernel_only cross
end
end TetraStereo.Clar.Product
