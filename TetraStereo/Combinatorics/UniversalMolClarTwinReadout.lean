module

public import TetraStereo.Combinatorics.UniversalMolClarTwinRows
public import TetraStereo.Combinatorics.UniversalMolClarObliqueReadout

@[expose] public section

/-! # One fixed two-axis basis resolves all real product probabilities -/
namespace TetraStereo.Clar.Twin
open Finset Columns Product Stripe MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {t : ℝ}

variable [Fintype I] {f h : Poly (Sites I)}

def reading (t : ℝ) (c : Chart E) (z : Bits I) (d : Double E) :=
  Product.intensity (basis t c z) (column d)

theorem coordinates (t : ℝ) (c : Chart E) (x : Double E → ℂ) (z : Bits I) :
    Product.intensity (basis t c z) (combination x) =
      Oblique.pairing (reading t c z) x := by
  simp only [combination,map_sum,reading,Oblique.pairing,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun d _ => by rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

theorem separating (ht : t ≠ 0) (c : Chart E) (x : Double E → ℂ)
    (zero : ∀ z, Oblique.pairing (reading t c z) x = 0) : x = 0 :=
  funext (intensity_full ht c x zero)

theorem determined (ht : t ≠ 0) (c : Chart E) (hf : Generated E f) (hh : Generated E h)
    (eq : ∀ z, Product.intensity (basis t c z) f = Product.intensity (basis t c z) h) :
    f = h := by
  obtain ⟨x,hx⟩ := Columns.coefficients hf
  obtain ⟨y,hy⟩ := Columns.coefficients hh
  change f = combination x at hx
  change h = combination y at hy
  rw [hx,hy]
  have k : x-y = 0 := by
    apply separating ht c
    intro z
    rw [map_sub,←coordinates,←coordinates,←hx,←hy,eq,sub_self]
  rw [sub_eq_zero.mp k]

theorem complete (ht : t ≠ 0) (c : Chart E) :
    Complete E (fun z => Product.probability (basis t c z)) := by
  intro f h hf hh eq
  exact determined ht c hf.generated hh.generated fun z => by
    rw [←Product.exact_value (real_basis t c z) hf,←Product.exact_value (real_basis t c z) hh,eq]

theorem xz (ht : t ≠ 0) (c : Chart E) (hf : PhysicalData E f) (hh : PhysicalData E h) :
    (∀ z, Product.probability (basis t c z) f = Product.probability (basis t c z) h) ↔
    (∀ w : Event I, w.probability f = w.probability h) := by
  rw [statistics c hf hh]
  exact ⟨complete ht c _ _ hf hh,by rintro rfl _;rfl⟩

theorem all_products (ht : t ≠ 0) (c : Chart E) (hf : PhysicalData E f)
    (hh : PhysicalData E h) :
    (∀ z, Product.probability (basis t c z) f = Product.probability (basis t c z) h) ↔
    (∀ W, Product.IsReal W → Product.probability W f = Product.probability W h) :=
  ⟨fun eq W _ => by rw [complete ht c _ _ hf hh eq],fun eq z => eq _ (real_basis t c z)⟩

def Resolves (t : ℝ) (c : Chart E) (U : Finset (Bits I)) :=
  ∀ f h, Generated E f → Generated E h → traceZ f = traceZ h →
    (∀ z ∈ U, Product.intensity (basis t c z) f = Product.intensity (basis t c z) h) →
    f = h

theorem Resolves.complete {U : Finset (Bits I)} (r : Resolves t c U) :
    Complete E (fun z : ↥U => Product.probability (basis t c z.val)) := by
  intro f h hf hh eq
  refine r f h hf.generated hh.generated (hf.trace.trans hh.trace.symm) fun z hz => ?_
  rw [←Product.exact_value (real_basis t c z) hf,←Product.exact_value (real_basis t c z) hh]
  exact congrArg Complex.ofReal (eq ⟨z,hz⟩)

theorem selected (ht : t ≠ 0) (c : Chart E) :
    ∃ U : Finset (Bits I), U.card = Fintype.card (Double E) - 1 ∧ Resolves t c U := by
  let r := fun d : Double E => traceZ (column d)
  obtain ⟨U,len,full⟩ := Oblique.select (fun z => Oblique.pairing (reading t c z))
    (separating ht c) (Oblique.pairing r).ker
  have measure : Resolves t c U := by
    intro f h hf hh mass eq
    obtain ⟨x,hx⟩ := Columns.coefficients hf
    obtain ⟨y,hy⟩ := Columns.coefficients hh
    change f = combination x at hx
    change h = combination y at hy
    have k : x-y = 0 := by
      apply full
      · rw [LinearMap.mem_ker,map_sub]
        unfold r
        rw [←Oblique.total_eval,←Oblique.total_eval,←hx,←hy,mass,sub_self]
      intro z hz
      rw [map_sub,←coordinates,←coordinates,←hx,←hy,eq z hz,sub_self]
    rw [hx,hy,sub_eq_zero.mp k]
  exact ⟨U,le_antisymm (len.trans (Oblique.sliced r trace_column))
    (by simpa only [Fintype.card_coe] using measure.complete.lower c),measure⟩

theorem minimum (ht : t ≠ 0) (c : Chart E) :
    (∃ U : Finset (Bits I), U.card = Fintype.card (Double E) - 1 ∧
      Complete E (fun z : ↥U => Product.probability (basis t c z.val))) ∧
    (∀ {T : Type*} [Fintype T] (L : T → Poly (Sites I) →ₗ[ℝ] ℝ),
      Complete E L → Fintype.card (Double E) - 1 ≤ Fintype.card T) := by
  obtain ⟨U,len,ok⟩ := selected ht c
  exact ⟨⟨U,len,ok.complete⟩,fun _ k => k.lower c⟩

assert_kernel_only determined
assert_kernel_only complete
assert_kernel_only xz
assert_kernel_only all_products
assert_kernel_only selected
assert_kernel_only minimum
end
end TetraStereo.Clar.Twin
