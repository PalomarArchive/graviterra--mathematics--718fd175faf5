module

public import TetraStereo.Combinatorics.UniversalMolClarStripeRows

@[expose] public section

/-! # Recovering a normalized intensity with one stripe event omitted -/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {f g : Poly (Sites I)} {a b : Double E → ℂ} {t : Double E}

theorem subtract (a b : Double E → ℂ) :
    combination (a-b) = combination a - combination b := by
  simp only [combination,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

theorem extract (c : Chart E) (h : ∀ d, eval (probe c d) (combination a) =
    eval (probe c d) (combination b)) : a = b := by
  have s := solve c (S := univ) (a := a-b) (fun _ _ _ _ => mem_univ _)
    (fun d _ => by rw [subtract,map_sub,h d,sub_self])
  exact funext fun d => sub_eq_zero.mp (s d (mem_univ _))

theorem trace_column (d : Double E) : traceZ (column d) ≠ 0 := by
  let X := univ.filter (compatible d)
  have x : (fun _ => false) ∈ X := mem_filter.mpr
    ⟨mem_univ _,fun _ => rfl,fun _ => rfl⟩
  have k : traceZ (column d) = (X.card : ℂ) := by
    simp [traceZ,corner,entry,X]
  exact k.symm ▸ Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,x⟩).ne'

theorem extract_except (c : Chart E) (maximal : ∀ d, size c d ≤ size c t)
    (mass : traceZ (combination a) = traceZ (combination b))
    (h : ∀ d, d ≠ t → eval (probe c d) (combination a) = eval (probe c d) (combination b)) :
    a = b := by
  have s := solve c (S := univ.erase t) (a := a-b) (by
    intro d _ e lt
    exact mem_erase.mpr ⟨fun k => (k ▸ lt).not_ge (maximal d),mem_univ _⟩)
    (fun d hd => by rw [subtract,map_sub,h d (mem_erase.mp hd).1,sub_self])
  have off (i) (ne : i ≠ t) : (a-b) i = 0 := s _ (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have single : combination (a-b) = C ((a-b) t) * column t := by
    rw [combination,sum_eq_single_of_mem t (mem_univ _)]
    intro i _ ne
    rw [off i ne,map_zero,zero_mul]
  have eq : traceZ (combination (a-b)) = 0 := by
    rw [subtract,traceZ]
    simp only [map_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr mass
  rw [single,traceZ] at eq
  simp only [map_mul,eval_C,←mul_sum] at eq
  have z := (mul_eq_zero.mp eq).resolve_right (trace_column t)
  apply sub_eq_zero.mp
  funext i
  by_cases he : i = t
  · rw [he];exact z
  exact off i he

theorem recover (c : Chart E) (hf : Generated E f) (hg : Generated E g)
    (h : ∀ d, eval (probe c d) f = eval (probe c d) g) : f = g := by
  obtain ⟨a,rfl⟩ := Columns.coefficients hf
  obtain ⟨b,rfl⟩ := Columns.coefficients hg
  rw [extract (a := a) (b := b) c h]

theorem recover_except (c : Chart E) (maximal : ∀ d, size c d ≤ size c t)
    (hf : Generated E f) (hg : Generated E g)
    (mass : traceZ f = traceZ g)
    (h : ∀ d, d ≠ t → eval (probe c d) f = eval (probe c d) g) : f = g := by
  obtain ⟨a,rfl⟩ := Columns.coefficients hf
  obtain ⟨b,rfl⟩ := Columns.coefficients hg
  rw [extract_except (a := a) (b := b) c maximal mass h]

theorem conditional (c : Chart E) (hf : Generated E f) (hg : Generated E g)
    (tf : traceZ f = 1) (tg : traceZ g = 1) (u : ℂ)
    (h : ∀ d, eval (probe c d) f = u * eval (probe c d) g) : u = 1 ∧ f = g := by
  have eq := recover c hf (show Generated E (C u * g) from .scale u hg)
    (fun d => by rw [map_mul,eval_C,h])
  have e : traceZ f = u * traceZ g := by simp [eq,traceZ,mul_sum]
  rw [tf,tg,mul_one] at e
  exact ⟨e.symm,by simpa [←e] using eq⟩

assert_kernel_only recover
assert_kernel_only recover_except
assert_kernel_only conditional
end
end TetraStereo.Clar.Stripe
