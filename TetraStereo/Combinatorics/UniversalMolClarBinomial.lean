module

public import TetraStereo.Combinatorics.UniversalMolClarInterpolation

@[expose] public section

/-! # A uniform binomial bound by counting commutative products

No algebraic closure, genericity or transversality argument is used.
All that is needed for the count is the dimension of the space of
homogeneous polynomials of the interpolation degree.
-/
namespace TetraStereo.Clar.Frame
open Module Submodule Finset
open scoped Classical ComplexConjugate Pointwise
noncomputable section
variable {I V S : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r : I → Dual ℂ V} {x : S → V}

def monomial {n : ℕ} (f : I → S → ℂ) (b : Sym I n) :=
  ((b : Multiset I).map f).prod

theorem powers (f : I → S → ℂ) (n : ℕ) :
    (Set.range f) ^ n ⊆ Set.range (monomial (n := n) f) := by
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero,Set.mem_one] at hz
    exact ⟨Sym.mk 0 rfl,hz.symm⟩
  | succ n ih =>
    rw [pow_succ']
    rintro z ⟨u,⟨i,rfl⟩,v,hv,rfl⟩
    obtain ⟨b,rfl⟩ := ih hv
    exact ⟨Sym.cons i b,by simp [monomial,Sym.coe_cons]⟩

theorem dimension [Fintype S] (x : S → V) (n : ℕ) :
    finrank ℂ ↥(linear x ^ n) ≤ (finrank ℂ V + n - 1).choose n := by
  let b := finBasis ℂ (Dual ℂ V)
  let f := evaluate x ∘ b
  have e : linear x = span ℂ (Set.range f) := by
    rw [show Set.range f = evaluate x '' Set.range b from Set.range_comp ..,
      ← Submodule.map_span,b.span_eq,Submodule.map_top]
    rfl
  have le : linear x ^ n ≤ span ℂ (Set.range (monomial (n := n) f)) := by
    rw [e,span_pow]
    exact span_mono (powers f n)
  apply (finrank_mono le).trans
  apply (finrank_range_le_card (R := ℂ) (monomial (n := n) f)).trans
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,Subspace.dual_finrank_eq]

def bound (d : ℕ) := (2*d-2).choose (d-1)

theorem binomial [Fintype S] (h : Intersecting r) (cal : Calibrated r x)
    (d : 0 < finrank ℂ V) (inj : Function.Injective x) :
    Fintype.card S ≤ bound (finrank ℂ V) := by
  have g := dimension x (finrank ℂ V - 1)
  rwa [interpolate h cal d inj,finrank_top,finrank_pi,
    show finrank ℂ V + (finrank ℂ V - 1) - 1 = 2 * finrank ℂ V - 2 by omega] at g

/-- Finiteness itself is a conclusion. The bound is stated on
the set of signals, without presupposing a finite list. -/
theorem finite_set (h : Intersecting r) (d : 0 < finrank ℂ V) {X : Set V}
    (cal : Calibrated r (fun x : X => x.val)) :
    ∃ T : Finset V, (T : Set V) = X ∧ T.card ≤ bound (finrank ℂ V) := by
  have le (T : Finset V) (inc : (T : Set V) ⊆ X) : T.card ≤ bound (finrank ℂ V) := by
    have e : Calibrated r (fun x : T => x.val) := by
      obtain ⟨⟨a,ha⟩,f⟩ := cal
      refine ⟨⟨a,fun x => ha ⟨x,inc x.2⟩⟩,fun i => ?_⟩
      obtain ⟨c,hc⟩ := f i
      exact ⟨c,fun x => hc ⟨x,inc x.2⟩⟩
    simpa using binomial h e d Subtype.val_injective
  have fin : X.Finite := by
    by_contra no
    obtain ⟨T,inc,e⟩ := Set.Infinite.exists_subset_card_eq no (bound (finrank ℂ V) + 1)
    have l := le T inc
    omega
  exact ⟨fin.toFinset,fin.coe_toFinset,le _ (by simp)⟩

assert_kernel_only dimension
assert_kernel_only binomial
assert_kernel_only finite_set
end
end TetraStereo.Clar.Frame
