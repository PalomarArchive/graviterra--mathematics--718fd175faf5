module

public import TetraStereo.HollowDenominator
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! Extract an integral simplex from a spanning set of projected contacts.
The contacts may be infinite and the mark need not belong to their convex hull. -/

noncomputable section
open Set MeasureTheory
namespace Hollow.Diameter

variable {n : ℕ} {T Q : Set (Space n)}

theorem basis_edge_ne_zero (b : AffineBasis (Fin (n+1)) ℝ (Space n)) :
    (edgeMatrix b).det ≠ 0 := by
  let u : Fin n → {j : Fin (n+1) // j ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hu : Function.Injective u := by
    intro i j h
    exact Fin.succ_injective n (congrArg Subtype.val h)
  have he : (edgeMatrix b).col = b.basisOf 0 ∘ u := by
    funext i
    rw [Function.comp_apply, AffineBasis.basisOf_apply]
    rfl
  refine ((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero
  rw [← Matrix.linearIndependent_col_iff_isUnit, he]
  exact (b.basisOf 0).linearIndependent.comp u hu

theorem contact_simplex (full : affineSpan ℝ T = ⊤) :
    ∃ V : Fin (n+1) → Space n, (∀ i, V i ∈ T) ∧ (edgeMatrix V).det ≠ 0 := by
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis full
  let : Fintype s := b.setFinite.fintype
  let e : s ≃ Fin (n+1) := Fintype.equivOfCardEq (by
    rw [b.card_eq_finrank_add_one]
    simp)
  refine ⟨b.reindex e, ?_, basis_edge_ne_zero _⟩
  intro i
  rw [AffineBasis.reindex_apply, hb]
  exact hs (e.symm i).property

/-- The same bounded positive denominator works for every lattice mark and
every affine function integral on a fixed spanning set. -/
theorem contact_denominator (cv : Convex ℝ Q) (cp : IsCompact Q)
    (full : affineSpan ℝ T = ⊤) (lat : T ⊆ Lattice n) (sub : T ⊆ Q) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (n.factorial : ℝ) * volume.real Q ∧
      ∀ f : Space n →ᵃ[ℝ] ℝ, (∀ x ∈ T, ∃ k : ℤ, f x = k) →
      ∀ o ∈ Lattice n, ∃ k : ℤ, (d : ℝ) * f o = k := by
  obtain ⟨V,hV,hdet⟩ := contact_simplex full
  have latV : ∀ i, V i ∈ Lattice n := fun i => lat (hV i)
  obtain ⟨d,hd⟩ := integer_simplex V latV
  rw [simplex_mass] at hd
  refine ⟨d, ?_, ?_, ?_⟩
  · have h : (0 : ℝ) < d := hd ▸ abs_pos.mpr hdet
    exact_mod_cast h
  · rw [← hd, ← simplex_mass]
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (convexHull_min (range_subset_iff.mpr (fun i => sub (hV i))) cv)
      cp.measure_lt_top.ne) (by positivity)
  intro f hf o ho
  obtain ⟨m,k,hm,hk⟩ := integral_height V latV o ho f (fun i => hf _ (hV i))
  rw [← hd, ← hm]
  rcases le_total 0 (m : ℝ) with pos | neg
  · exact ⟨k, by rw [abs_of_nonneg pos, hk]⟩
  exact ⟨-k, by rw [abs_of_nonpos neg, neg_mul, hk, Int.cast_neg]⟩

theorem marked_contact_bound (cv : Convex ℝ Q) (cp : IsCompact Q)
    (full : affineSpan ℝ T = ⊤) (lat : T ⊆ Lattice n) (sub : T ⊆ Q)
    (o : Space n) (ho : o ∈ Lattice n) (f : Space n →ᵃ[ℝ] ℝ)
    (ht : ∀ x ∈ T, ∃ k : ℤ, f x = k) (r : ℤ) (hr : (r : ℝ) < f o) :
    (r : ℝ) + 1 / ((n.factorial : ℝ) * volume.real Q) ≤ f o := by
  obtain ⟨V,hV,h⟩ := contact_simplex full
  exact marked_height_bound cv cp V (fun i => lat (hV i)) (fun i => sub (hV i)) h
    o ho f (fun i => ht _ (hV i)) r hr

theorem marked_contact_bound_below (cv : Convex ℝ Q) (cp : IsCompact Q)
    (full : affineSpan ℝ T = ⊤) (lat : T ⊆ Lattice n) (sub : T ⊆ Q)
    (o : Space n) (ho : o ∈ Lattice n) (f : Space n →ᵃ[ℝ] ℝ)
    (ht : ∀ x ∈ T, ∃ k : ℤ, f x = k) (r : ℤ) (hr : f o < (r : ℝ)) :
    f o + 1 / ((n.factorial : ℝ) * volume.real Q) ≤ (r : ℝ) := by
  have h := marked_contact_bound cv cp full lat sub o ho (-f)
    (fun x hx => by
      obtain ⟨k,hk⟩ := ht x hx
      exact ⟨-k, by simp [hk]⟩) (-r) (by simp [hr])
  simp only [Int.cast_neg, FunLike.coe_neg, Pi.neg_apply] at h
  linarith

/-- Linear spanning suffices when zero lies in the convex hull of tight points. -/
theorem contact_span_of_zero (lin : Submodule.span ℝ T = ⊤) (hz : 0 ∈ convexHull ℝ T) :
    affineSpan ℝ T = ⊤ := by
  have h : (0 : Space n) ∈ affineSpan ℝ T := convexHull_subset_affineSpan _ hz
  have he : (affineSpan ℝ T : Set (Space n)) = Set.univ := by
    rw [← affineSpan_insert_eq_affineSpan ℝ h, affineSpan_insert_zero, lin]
    rfl
  apply top_unique
  intro x _
  exact show x ∈ (affineSpan ℝ T : Set (Space n)) from he.symm ▸ mem_univ x

/-- Projecting tight generators can identify points. Any witness in the image
supplies a valid integral height, with no uniqueness or enumeration needed. -/
theorem marked_projected_bound (cv : Convex ℝ Q) (cp : IsCompact Q)
    {C : Set (Space n × ℝ)} (lin : Submodule.span ℝ (Prod.fst '' C) = ⊤)
    (hz : 0 ∈ convexHull ℝ (Prod.fst '' C))
    (lat : ∀ p ∈ C, p.1 ∈ Lattice n ∧ ∃ k : ℤ, p.2 = k)
    (sub : Prod.fst '' C ⊆ Q) (f : Space n →ᵃ[ℝ] ℝ)
    (tight : ∀ p ∈ C, f p.1 = p.2) (r : ℤ) (hr : (r : ℝ) < f 0) :
    (r : ℝ) + 1 / ((n.factorial : ℝ) * volume.real Q) ≤ f 0 := by
  refine marked_contact_bound cv cp (contact_span_of_zero lin hz) ?_ sub 0
    ⟨0, by ext; simp⟩ f ?_ r hr
  · rintro _ ⟨p,hp,rfl⟩
    exact (lat _ hp).1
  rintro _ ⟨p,hp,rfl⟩
  rw [tight _ hp]
  exact (lat _ hp).2

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.contact_span_of_zero
assert_kernel_only Hollow.Diameter.marked_projected_bound
#print axioms Hollow.Diameter.marked_projected_bound
assert_kernel_only Hollow.Diameter.basis_edge_ne_zero
assert_kernel_only Hollow.Diameter.contact_simplex
assert_kernel_only Hollow.Diameter.contact_denominator
#print axioms Hollow.Diameter.contact_denominator
assert_kernel_only Hollow.Diameter.marked_contact_bound
assert_kernel_only Hollow.Diameter.marked_contact_bound_below
#print axioms Hollow.Diameter.marked_contact_bound
#print axioms Hollow.Diameter.marked_contact_bound_below
