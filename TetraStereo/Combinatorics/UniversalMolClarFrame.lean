module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TetraStereo.KernelOnly

@[expose] public section

/-! # Complementary rows and interpolation on an intensity fiber

For a complex frame with no two disjoint nonzero signals, the rows
outside any proper subspace of the dual still span. Consequently
products of d linear functions can be expressed using products of
d independent measurement rows. Here d is the signal dimension.
-/
namespace TetraStereo.Clar.Frame
open Module Submodule Finset
open scoped Classical ComplexConjugate Pointwise
noncomputable section
variable {I V S : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def Intersecting (r : I → Dual ℂ V) :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ i, r i x ≠ 0 ∧ r i y ≠ 0

theorem annihilate {W : Submodule ℂ (Dual ℂ V)} (h : W ≠ ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ a ∈ W, a v = 0 := by
  have nz : W.dualCoannihilator ≠ ⊥ := by
    intro eq
    apply h
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),eq,dualAnnihilator_bot]
  obtain ⟨v,hv,ne⟩ := exists_mem_ne_zero_of_ne_bot nz
  exact ⟨v,ne,(mem_dualCoannihilator v).mp hv⟩

variable {r : I → Dual ℂ V}

theorem outside (h : Intersecting r) {W : Submodule ℂ (Dual ℂ V)} (hw : W ≠ ⊤) :
    span ℂ (r '' {i | r i ∉ W}) = ⊤ := by
  by_contra ne
  obtain ⟨x,nx,hx⟩ := annihilate hw
  obtain ⟨y,ny,hy⟩ := annihilate ne
  obtain ⟨i,a,b⟩ := h x y nx ny
  exact b (hy _ (subset_span ⟨i,fun t => a (hx _ t),rfl⟩))

def rows (r : I → Dual ℂ V) (T : Finset I) := span ℂ (r '' (T : Set I))

omit [FiniteDimensional ℂ V] in
theorem row_mem {T : Finset I} {i} (hi : i ∈ T) : r i ∈ rows r T :=
  subset_span ⟨i,hi,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem row_dim (r : I → Dual ℂ V) (T : Finset I) :
    finrank ℂ (rows r T) ≤ T.card := by
  unfold rows
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

theorem extend_rows {T : Finset I} (e : finrank ℂ (rows r T) = T.card)
    {i} (h : r i ∉ rows r T) : finrank ℂ (rows r (insert i T)) = (insert i T).card := by
  have ni : i ∉ T := fun hi => h (row_mem hi)
  have lt : rows r T < rows r (insert i T) := by
    apply lt_of_le_not_ge
    · exact span_mono (Set.image_mono (show (T : Set I) ⊆ ↑(insert i T) from
        fun _ hi => mem_insert_of_mem hi))
    · exact fun le => h (le (row_mem (mem_insert_self ..)))
  have inc := finrank_lt_finrank_of_lt lt
  apply le_antisymm (row_dim ..)
  rw [card_insert_of_notMem ni,← e]
  exact inc

def evaluate (x : S → V) : Dual ℂ V →ₗ[ℂ] (S → ℂ) where
  toFun a := fun s => a (x s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linear (x : S → V) := LinearMap.range (evaluate x)
def term (r : I → Dual ℂ V) (x : S → V) (T : Finset I) := ∏ i ∈ T, evaluate x (r i)

omit [FiniteDimensional ℂ V] in
theorem term_mem (r : I → Dual ℂ V) (x : S → V) (T : Finset I) :
    term r x T ∈ linear x ^ T.card := by
  unfold term
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,pow_zero];exact Submodule.one_le.mp le_rfl
  | insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul_mem_mul (show evaluate x (r i) ∈ linear x from ⟨r i,rfl⟩) ih

/-- Universal expansion into basis products. The target space can
be any linear subspace of functions on any sample set. -/
theorem basis_products (h : Intersecting r) (x : S → V) {P : Submodule ℂ (S → ℂ)}
    (hp : ∀ T : Finset I, T.card = finrank ℂ V → rows r T = ⊤ → term r x T ∈ P) :
    linear x ^ finrank ℂ V ≤ P := by
  suffices step : ∀ m : ℕ, ∀ T : Finset I,
      finrank ℂ (rows r T) = T.card → m + T.card = finrank ℂ V →
      ∀ f ∈ linear x ^ m, f * term r x T ∈ P by
    intro f hf
    simpa [term] using step _ ∅ (by rw [rows, Finset.coe_empty]; simp) (by simp) f hf
  intro m
  induction m with
  | zero =>
    intro T hd ht f hf
    rw [zero_add] at ht
    have top : rows r T = ⊤ := eq_top_of_finrank_eq
      (hd.trans (ht.trans Subspace.dual_finrank_eq.symm))
    rw [pow_zero,Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    rw [← Algebra.smul_def]
    exact P.smul_mem c (hp T ht top)
  | succ m ih =>
    intro T hd ht f hf
    have nt : rows r T ≠ ⊤ := by
      intro eq
      rw [eq,finrank_top,Subspace.dual_finrank_eq] at hd
      omega
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun u => u * term r x T ∈ P) hf ?_ ?_
    · intro f hf g hg
      obtain ⟨a,rfl⟩ := hg
      have mem : a ∈ span ℂ (r '' {i | r i ∉ rows r T}) := by rw [outside h nt];trivial
      induction mem using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i,(hi : r i ∉ rows r T),rfl⟩ := hu
        have ni : i ∉ T := fun e => hi (row_mem e)
        have l := ih (insert i T) (extend_rows hd hi)
          (by rw [card_insert_of_notMem ni];omega) f hf
        rw [term,prod_insert ni,← mul_assoc] at l
        exact l
      | zero => simp
      | add a b _ _ ha hb => rw [map_add,mul_add,add_mul];exact P.add_mem ha hb
      | smul c a _ ha => rw [map_smul,mul_smul_comm,smul_mul_assoc];exact P.smul_mem c ha
    · intro a b ha hb;rw [add_mul];exact P.add_mem ha hb

assert_kernel_only outside
assert_kernel_only basis_products
end
end TetraStereo.Clar.Frame
