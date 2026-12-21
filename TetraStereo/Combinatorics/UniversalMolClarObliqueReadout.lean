module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueSelect

@[expose] public section

/-! # Universal single-setting readout on the honeycomb

The same sitewise assignment of three real axes works in every
finite chart. A subset of D-1 entries suffices at trace one, where
D counts doubled drawings. Only their intensity is asserted to be
determined for general mixed targets.
-/
namespace TetraStereo.Clar.Oblique
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {f g : Poly (Sites I)} {S : Finset (Bits I)}

def row (c : Chart E) (z : Bits I) (d : Double E) :=
  Product.intensity (basis c z) (column d)

theorem row_eval (c : Chart E) (x : Double E → ℂ) (z : Bits I) :
    Product.intensity (basis c z) (combination x) = pairing (row c z) x := by
  simp only [combination,map_sum,row,pairing,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun d _ => by
    rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

theorem total_eval (x : Double E → ℂ) :
    traceZ (combination x) = pairing (fun d => traceZ (column d)) x := by
  simp only [combination,traceZ,map_sum,map_mul,eval_C,pairing,LinearMap.coe_mk,
    AddHom.coe_mk,mul_sum]
  exact sum_comm

theorem separating (c : Chart E) (x : Double E → ℂ)
    (h : ∀ z, pairing (row c z) x = 0) : x = 0 := funext (intensity_full c x h)

theorem determined (c : Chart E) (hf : Generated E f) (hg : Generated E g)
    (eq : ∀ z, Product.intensity (basis c z) f = Product.intensity (basis c z) g) : f = g := by
  obtain ⟨x,hx⟩ := Columns.coefficients hf
  obtain ⟨y,hy⟩ := Columns.coefficients hg
  change f = combination x at hx
  change g = combination y at hy
  rw [hx,hy]
  have k : x-y = 0 := by
    apply separating c
    intro z
    rw [map_sub,←row_eval,←row_eval,←hx,←hy,eq,sub_self]
  rw [sub_eq_zero.mp k]

theorem complete (c : Chart E) :
    Complete E (fun z => Product.probability (basis c z)) := by
  intro f g hf hg h
  exact determined c hf.generated hg.generated fun z => by
    rw [←Product.exact_value (real_basis c z) hf,←Product.exact_value (real_basis c z) hg,h]

theorem all_products (c : Chart E) (hf : PhysicalData E f) (hg : PhysicalData E g) :
    (∀ z, Product.probability (basis c z) f = Product.probability (basis c z) g) ↔
    (∀ W, Product.IsReal W → Product.probability W f = Product.probability W g) := by
  constructor
  · intro eq W _
    rw [complete c _ _ hf hg eq]
  exact fun h z => h _ (real_basis c z)

theorem xz (c : Chart E) (hf : PhysicalData E f) (hg : PhysicalData E g) :
    (∀ z, Product.probability (basis c z) f = Product.probability (basis c z) g) ↔
    (∀ w : Event I, w.probability f = w.probability g) := by
  rw [statistics c hf hg]
  exact ⟨complete c _ _ hf hg,by rintro rfl _;rfl⟩

theorem minimum (c : Chart E) :
    (∃ T : Finset (Bits I), T.card = Fintype.card (Double E) - 1 ∧
      Complete E (fun z : ↥T => Product.probability (basis c z.val))) ∧
    (∀ {T : Type*} [Fintype T] (L : T → Poly (Sites I) →ₗ[ℝ] ℝ),
      Complete E L → Fintype.card (Double E) - 1 ≤ Fintype.card T) := by
  refine ⟨?_,fun _ k => k.lower c⟩
  let t := fun d : Double E => traceZ (column d)
  obtain ⟨T,len,full⟩ := select (fun z => pairing (row c z)) (separating c) (pairing t).ker
  have measure : Complete E (fun z : ↥T => Product.probability (basis c z.val)) := by
    intro f g hf hg eq
    obtain ⟨x,hx⟩ := Columns.coefficients hf.generated
    obtain ⟨y,hy⟩ := Columns.coefficients hg.generated
    change f = combination x at hx
    change g = combination y at hy
    have h : x-y = 0 := by
      apply full
      · rw [LinearMap.mem_ker,map_sub]
        unfold t
        rw [←total_eval,←total_eval,←hx,←hy,hf.trace,hg.trace,sub_self]
      intro z hz
      rw [map_sub,←row_eval,←row_eval,←hx,←hy,←Product.exact_value (real_basis c z) hf,
        ←Product.exact_value (real_basis c z) hg,eq ⟨z,hz⟩,sub_self]
    rw [hx,hy,sub_eq_zero.mp h]
  exact ⟨T,le_antisymm (len.trans (sliced t trace_column))
    (by simpa only [Fintype.card_coe] using measure.lower c),measure⟩

assert_kernel_only determined
assert_kernel_only complete
assert_kernel_only all_products
assert_kernel_only xz
assert_kernel_only minimum
end
end TetraStereo.Clar.Oblique
