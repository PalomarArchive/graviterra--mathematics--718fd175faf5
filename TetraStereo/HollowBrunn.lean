module

public import TetraStereo.HollowBandSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Brunn–Minkowski by section maxima, for nonempty compact sets.
For positive volume the induction integrates the one-dimensional
addition inequality on matched fractions of the maximum section mass.
The power comparison removes the dependence on the two maxima. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Slicing
open Simplex

theorem point_mass {S : Set (Vec 0)} (hs : S.Nonempty) : volume.real S = 1 := by
  obtain ⟨x,hx⟩ := hs
  have e : S = univ := eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
  simp [e,measureReal_def,Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) (0 : Vec 0)]

theorem split_compact {n : ℕ} {S : Set (Vec (n+1))} (hs : IsCompact S) :
    IsCompact (split n ⁻¹' S) := by
  let f : Vec (n+1) → ℝ × Vec n := fun x => (x 0,fun i => x i.succ)
  have hc : Continuous f := by unfold f; fun_prop
  have id (p : ℝ × Vec n) : f (split n p) = p := by
    rcases p with ⟨x,y⟩
    simp [f,split_zero,split_succ]
  have eq : split n ⁻¹' S = f '' S := by
    ext p
    refine ⟨fun hp => ⟨_,hp,id p⟩,?_⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (split n).surjective x
    rwa [id,mem_preimage]
  exact eq.symm ▸ hs.image hc

theorem split_add {n : ℕ} (x y : ℝ × Vec n) :
    split n (x+y) = split n x + split n y := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change split n (a+b,x+y) = _
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [split_zero,split_succ]

theorem brunn_minkowski (n : ℕ) : SumBound (Vec n) n := by
  induction n with
  | zero =>
    intro A B C _ _ _ an bn add a b _ _ _ _
    obtain ⟨x,hx⟩ := an
    obtain ⟨y,hy⟩ := bn
    rw [point_mass (show C.Nonempty from ⟨_,add x hx y hy⟩),pow_zero]
  | succ n ih =>
    have units : n = 0 → ∀ S : Set (ℝ × Vec n), ∀ x ∈ base S, mass S x = 1 := by
      rintro rfl S _ ⟨⟨x,y⟩,hx,rfl⟩
      exact point_mass (show (fibre S x).Nonempty from ⟨y,hx⟩)
    intro A B C ha hb hc an bn add a b ap bp av bv
    rw [measureReal_def,← (split_preserves n).measure_preimage_equiv] at av bv ⊢
    refine product_step ih units (split_compact ha) (split_compact hb) (split_compact hc)
      (an.preimage (split n).surjective) (bn.preimage (split n).surjective) ?_ ap bp av bv
    intro x hx y hy
    rw [mem_preimage,split_add]
    exact add _ hx _ hy

theorem weighted {n : ℕ} {A B C : Set (Vec n)}
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (an : A.Nonempty) (bn : B.Nonempty)
    {s t : ℝ} (sp : 0 ≤ s) (tp : 0 ≤ t)
    (mix : ∀ x ∈ A, ∀ y ∈ B, s • x + t • y ∈ C)
    {a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (av : a^n ≤ volume.real A) (bv : b^n ≤ volume.real B) :
    (s*a+t*b)^n ≤ volume.real C := by
  have scale (u z : ℝ) (hu : 0 ≤ u) (S : Set (Vec n)) (vs : z^n ≤ volume.real S) :
      (u*z)^n ≤ volume.real (u • S) := by
    rw [measureReal_def,Measure.addHaar_smul,abs_of_nonneg (pow_nonneg hu _),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hu _),mul_pow]
    simp only [Vec,Module.finrank_pi,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left vs (pow_nonneg hu _)
  refine brunn_minkowski n (ha.smul s) (hb.smul t) hc (an.image (s • ·)) (bn.image (t • ·)) ?_
    (mul_nonneg sp ap) (mul_nonneg tp bp) (scale s a sp A av) (scale t b tp B bv)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact mix x hx y hy

end Hollow.Slicing
assert_kernel_only Hollow.Slicing.brunn_minkowski
assert_kernel_only Hollow.Slicing.weighted
#print axioms Hollow.Slicing.brunn_minkowski
#print axioms Hollow.Slicing.weighted
