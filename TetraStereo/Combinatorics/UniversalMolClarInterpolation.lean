module

public import TetraStereo.Combinatorics.UniversalMolClarFrame

@[expose] public section

/-! # Low-degree interpolation of the whole fiber

Conjugating a measurement row inside a basis product cancels one
factor against its fixed squared modulus. Use one nonzero reading
as the phase convention. Thus degree d, and consequently every
higher degree, reduces to degree d-1 on the fiber.
-/
namespace TetraStereo.Clar.Frame
open Module Submodule Finset
open scoped Classical ComplexConjugate Pointwise
noncomputable section
variable {I V S : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r : I → Dual ℂ V} {x : S → V}

def Calibrated (r : I → Dual ℂ V) (x : S → V) :=
  (∃ a : Dual ℂ V, ∀ s, a (x s) = 1) ∧
  (∀ i, ∃ c : ℂ, ∀ s, conj (r i (x s)) * r i (x s) = c)

omit [FiniteDimensional ℂ V] in
theorem has_one (cal : Calibrated r x) : (1 : S → ℂ) ∈ linear x := by
  obtain ⟨a,ha⟩ := cal.1
  exact ⟨a,funext ha⟩

omit [FiniteDimensional ℂ V] in
theorem cancel_row (cal : Calibrated r x) (T : Finset I) (a : Dual ℂ V) (ha : a ∈ rows r T) :
    (fun s => conj (a (x s))) * term r x T ∈ linear x ^ (T.card - 1) := by
  unfold rows at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,hi,rfl⟩ := hb
    obtain ⟨c,hc⟩ := cal.2 i
    have p := term_mem r x (T.erase i)
    rw [card_erase_of_mem hi] at p
    have e : (fun s => conj (r i (x s))) * term r x T = c • term r x (T.erase i) := by
      rw [term,← mul_prod_erase _ _ hi,← mul_assoc]
      funext s
      rw [Pi.mul_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      change conj (r i (x s)) * r i (x s) * _ = _
      rw [hc]; rfl
    rw [e]
    exact smul_mem _ _ p
  | zero => simp [show (fun _ : S => (0 : ℂ)) = 0 from rfl]
  | add a b _ _ h g =>
    have e : (fun s => conj ((a+b) (x s))) =
        (fun s => conj (a (x s))) + (fun s => conj (b (x s))) := by funext s;simp
    rw [e,add_mul]
    exact add_mem h g
  | smul c a _ h =>
    have e : (fun s => conj ((c • a) (x s))) = conj c • (fun s => conj (a (x s))) := by
      funext s;simp
    rw [e,smul_mul_assoc]
    exact smul_mem _ _ h

theorem collapse (h : Intersecting r) (cal : Calibrated r x) :
    linear x ^ finrank ℂ V ≤ linear x ^ (finrank ℂ V - 1) := by
  apply basis_products h
  intro T ht hr
  obtain ⟨a,ha⟩ := cal.1
  have g := cancel_row cal T a (by rw [hr];trivial)
  have e : (fun s => conj (a (x s))) = 1 := by funext s; simp [ha]
  rwa [e,one_mul,ht] at g

theorem absorb (h : Intersecting r) (cal : Calibrated r x) (d : 0 < finrank ℂ V)
    {f g : S → ℂ} (hf : f ∈ linear x) (hg : g ∈ linear x ^ (finrank ℂ V - 1)) :
    f * g ∈ linear x ^ (finrank ℂ V - 1) := by
  apply collapse h cal
  have l := mul_mem_mul hf hg
  rwa [← pow_succ',Nat.sub_add_cancel d] at l

omit [FiniteDimensional ℂ V] in
theorem one_pow_mem (cal : Calibrated r x) (n : ℕ) : (1 : S → ℂ) ∈ linear x ^ n := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mp le_rfl
  | succ n ih =>
    rw [pow_succ]
    simpa using (mul_mem_mul ih (has_one cal))

omit [FiniteDimensional ℂ V] in
theorem separator (h : Intersecting r) (cal : Calibrated r x) (inj : Function.Injective x)
    (i j : S) (ne : j ≠ i) : ∃ f ∈ linear x, f i = 1 ∧ f j = 0 := by
  have n : x i - x j ≠ 0 := sub_ne_zero.mpr (inj.ne ne.symm)
  obtain ⟨k,e,_⟩ := h _ _ n n
  rw [map_sub] at e
  let c := (r k (x i) - r k (x j))⁻¹
  refine ⟨c • (evaluate x (r k) - r k (x j) • (1 : S → ℂ)),?_,?_,?_⟩
  · exact smul_mem _ _ (sub_mem (show evaluate x (r k) ∈ linear x from ⟨r k,rfl⟩)
      (smul_mem _ _ (has_one cal)))
  · simp [c,evaluate,e]
  · simp [evaluate]

theorem interpolate [Fintype S] (h : Intersecting r) (cal : Calibrated r x)
    (d : 0 < finrank ℂ V) (inj : Function.Injective x) :
    linear x ^ (finrank ℂ V - 1) = ⊤ := by
  let P := linear x ^ (finrank ℂ V - 1)
  have delta (i : S) : (fun j => if j = i then (1 : ℂ) else 0) ∈ P := by
    have step (T : Finset S) : ∃ f ∈ P, f i = 1 ∧ ∀ j ∈ T, j ≠ i → f j = 0 := by
      induction T using Finset.induction_on with
      | empty => exact ⟨1,one_pow_mem cal _,rfl,by simp⟩
      | insert j T _ ih =>
        obtain ⟨f,hf,hi,hT⟩ := ih
        by_cases ne : j = i
        · subst j
          exact ⟨f,hf,hi,fun a ha na => hT a (mem_of_mem_insert_of_ne ha na) na⟩
        obtain ⟨g,hg,gi,gj⟩ := separator h cal inj i j ne
        refine ⟨g * f,absorb h cal d hg hf,by simp [gi,hi],?_⟩
        intro a ha na
        rcases mem_insert.mp ha with rfl|ha
        · simp [gj]
        · simp [hT a ha na]
    obtain ⟨f,hf,hi,hf'⟩ := step univ
    have e : (fun j => if j = i then (1 : ℂ) else 0) = f := by
      funext j
      by_cases ne : j = i
      · simp [ne,hi]
      · simp [ne,hf' j (mem_univ _) ne]
    exact e.symm ▸ hf
  apply top_unique
  intro f _
  have eq : (∑ i, f i • (fun j => if j = i then (1 : ℂ) else 0)) = f := by
    funext j
    simp [Finset.sum_apply]
  rw [← eq]
  exact sum_mem fun i _ => P.smul_mem _ (delta i)

assert_kernel_only cancel_row
assert_kernel_only collapse
assert_kernel_only interpolate
end
end TetraStereo.Clar.Frame
