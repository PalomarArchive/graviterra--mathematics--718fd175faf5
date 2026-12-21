module

public import TetraStereo.Combinatorics.UniversalMolClarStripeMinimum
public import TetraStereo.Combinatorics.UniversalMolClarEarLaw

@[expose] public section

/-! # The exact one-axis rank test for mixtures

Full column rank is also necessary for transfer on all mixtures.
This converse uses the injectivity of the striped intensity model.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] {E : I → I → Prop}

def ZComplete (E : I → I → Prop) := Complete E (fun z => sample (pt z))

theorem mixed_transfer (c : Chart E) : ZComplete E ↔ Independent E := by
  constructor
  · intro ok
    have kill (a : Double E → ℝ) (z : ∀ x, eval (pt x) (model E a) = 0) : a = 0 := by
      obtain ⟨P,Q,hp,hq,f⟩ := realize a
      have s (x : Bits I) : sample (pt x) (raw P) = sample (pt x) (raw Q) := by
        rw [←sub_eq_zero,←map_sub,←f]
        exact congrArg Complex.re (z x)
      have m : trace (raw P) = trace (raw Q) := by
        simp only [trace,LinearMap.sum_apply,s]
      exact faithful c (f.trans (sub_eq_zero.mpr (Complete.unnormalized ok hp hq m s)))
    intro a h d
    have r : (fun j => (a j).re) = 0 := by
      apply kill
      intro z
      rw [model_eq,combination,map_sum]
      have e := congrArg (fun v : ℂ => (v.re : ℂ)) (h z)
      simp only [Complex.re_sum,Complex.ofReal_sum,Complex.zero_re,Complex.ofReal_zero] at e
      rw [←e]
      apply sum_congr rfl
      intro j _
      rw [map_mul,eval_C,corner,entry]
      split <;> simp
    have i : (fun j => (a j).im) = 0 := by
      apply kill
      intro z
      rw [model_eq,combination,map_sum]
      have e := congrArg (fun v : ℂ => (v.im : ℂ)) (h z)
      simp only [Complex.im_sum,Complex.ofReal_sum,Complex.zero_im,Complex.ofReal_zero] at e
      rw [←e]
      apply sum_congr rfl
      intro j _
      rw [map_mul,eval_C,corner,entry]
      split <;> simp
    exact Complex.ext (congrFun r d) (congrFun i d)
  · intro rank p q hp hq same
    apply inversion rank hp.generated hq.generated
    intro z
    exact (hp.re _ (point_grid z)).symm.trans
      ((congrArg Complex.ofReal (same z)).trans (hq.re _ (point_grid z)))

theorem mixed_pruning {u v : I} (uv : E u v) (c : Chart E)
    (d : Chart (Ear.extend E u v)) :
    ZComplete (Ear.extend E u v) ↔ ZComplete E := by
  rw [mixed_transfer d,mixed_transfer c,Ear.fusion uv]

theorem transfer_finite (h : Ear.Coincide E) : Ear.FiniteFibers E := by
  rw [Ear.finite_iff]
  intro p q hp hq z
  have cross (a : ℂ) : normSq (p + C a * q) = normSq (p - C a * q) := by
    apply (Ear.coincide_iff.mp h) _ _ (.add hp (.scale a hq))
    · rw [sub_eq_add_neg,← neg_mul,←map_neg]
      exact .add hp (.scale _ hq)
    intro w
    unfold Ear.Equal
    rw [map_add,map_sub,map_mul]
    rcases z w with e|e <;> simp [e]
  have u := cross 1
  have v := cross Complex.I
  have b : bar (C Complex.I : Poly (Sites I)) = -C Complex.I := by simp [bar]
  simp only [normSq,map_add,map_one,map_sub,map_mul,b,one_mul] at u v
  have nonzero : (C Complex.I : Poly (Sites I)) ≠ 0 := by simp
  have zero : 4 * C Complex.I * (p * bar q) = 0 := by
    linear_combination C Complex.I * u - v
  rcases mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (by intro h4; have w := congrArg (eval (fun _ => 0)) h4; rw [map_ofNat,map_zero] at w; norm_num at w) nonzero)) with e|e
  · exact .inl e
  exact .inr (by simpa using congrArg bar e)

theorem hierarchy (c : Chart E) :
    (ZComplete E ↔ Independent E) ∧
    (Independent E → Ear.Coincide E) ∧ (Ear.Coincide E → Ear.FiniteFibers E) :=
  ⟨mixed_transfer c,fun h => Ear.coincide_iff.mpr (Ear.transfer_of_rank h),transfer_finite⟩

assert_kernel_only mixed_transfer
assert_kernel_only mixed_pruning
assert_kernel_only hierarchy
end
end TetraStereo.Clar.Stripe
