module

public import TetraStereo.HollowFacetSupport
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Cone volumes by a rank-one update

Change the apex from zero to a point a by fixing the zero face of h.
The linear part of the resulting affine map is the identity plus a
rank-one map. Its determinant is h(a) / h(0).
-/

open MeasureTheory MeasureTheory.Measure Set Module
namespace Hollow.Facet
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A determinant computation reducing the dimension to one. -/
theorem det_update (u : ℝ →ₗ[ℝ] E) (v : E →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + u.comp v) = 1 + v (u 1) := by
  let b := Module.finBasis ℝ E
  let c := Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp c b c, ← LinearMap.toMatrix_id c, ← map_add,
    LinearMap.det_toMatrix, LinearMap.det_ring]
  rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {B F : Set E} {h : E →ᵃ[ℝ] ℝ} {a : E}

/-- Exact volume ratio. The base need not be a facet. -/
theorem move_apex (μ : Measure E) [μ.IsAddHaarMeasure]
    (hz : ∀ y ∈ F, h y = 0) (h0 : 0 < h 0) (ha : 0 < h a) :
    μ.real (convexHull ℝ (insert a F)) =
      h a / h 0 * μ.real (convexHull ℝ (insert (0:E) F)) := by
  let u := LinearMap.toSpanSingleton ℝ E a
  let v := (h 0)⁻¹ • h.linear
  let M := LinearMap.id + u.comp v
  have vl (x) : h.linear x = h x - h 0 := by
    simpa using h.linear_apply_vsub x 0
  have det : LinearMap.det M = h a / h 0 := by
    rw [show M = LinearMap.id + u.comp v from rfl, det_update]
    simp only [u, v, LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, one_smul,
      smul_eq_mul, vl]
    field_simp
    ring
  let T := AffineMap.mk' (fun x => M x + a) M (0:E) (by simp)
  have ft : T '' F = F := by
    have fix : EqOn T id F := by
      intro x hx
      change M x + a = x
      simp only [M, u, v, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul, vl, hz x hx,
        zero_sub, mul_neg, inv_mul_cancel₀ h0.ne', neg_smul, one_smul]
      exact neg_add_cancel_right _ _
    rw [image_congr fix, image_id]
  have im : (fun y => y + a) '' (M '' convexHull ℝ (insert (0:E) F)) =
      convexHull ℝ (insert a F) := by
    rw [image_image]
    change T '' convexHull ℝ (insert (0:E) F) = _
    rw [T.image_convexHull, image_insert_eq, ft]
    simp [T]
  rw [← im, measureReal_def, image_add_right, measure_preimage_add_right,
    addHaar_image_linearMap, det, abs_of_pos (div_pos ha h0), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos ha h0).le]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A pyramid over a nonempty compact convex base is closed. -/
theorem closed_pyramid (hf : IsCompact F) (hne : F.Nonempty) (hc : Convex ℝ F) (a : E) :
    IsClosed (convexHull ℝ (insert a F)) := by
  let L : E × ℝ → E := fun p => AffineMap.lineMap a p.1 p.2
  have c : Continuous L := by
    simp only [L, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_fst)
  have eq : convexHull ℝ (insert a F) = L '' (F ×ˢ Icc 0 1) := by
    rw [convexHull_insert hne, hc.convexHull_eq, convexJoin_singleton_left]
    ext x
    simp only [mem_iUnion, segment_eq_image_lineMap, mem_image]
    constructor
    · rintro ⟨y,hy,t,ht,ex⟩
      exact ⟨(y,t),⟨hy,ht⟩,ex⟩
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,ex⟩
      exact ⟨y,hy,t,ht,ex⟩
  rw [eq]
  exact ((hf.prod isCompact_Icc).image c).isClosed

/-- Input for a supporting face. All heights are normalized to δ / |B| at zero.
Here δ and |B| are ordinary measures in the same units. -/
structure Face (μ : Measure E) (B F : Set E) (a : E) (h : E →ᵃ[ℝ] ℝ) (δ : ℝ) : Prop where
  compact : IsCompact F
  convex : Convex ℝ F
  nonempty : F.Nonempty
  sub : F ⊆ B
  apex : a ∈ B
  zero : ∀ y ∈ F, h y = 0
  center : h 0 = δ / μ.real B
  range : ∀ y ∈ B, h y ∈ Icc 0 (h a)
  cone : δ ≤ μ.real (convexHull ℝ (insert (0:E) F))
  chord : CapChord (finrank ℝ E) (μ.real B) (h a) (μ.restrict B) h

variable {δ : ℝ}

theorem Face.peak (row : Face μ B F a h δ) (h0 : (0:E) ∈ B)
    (hw : 0 < μ.real B) (hd : 0 < δ) : Peak μ B F a h := by
  have hz : 0 < h 0 := row.center.symm ▸ div_pos hd hw
  have ha := hz.trans_le (row.range 0 h0).2
  refine ⟨row.convex, row.nonempty, row.sub, row.apex, closed_pyramid row.compact
    row.nonempty row.convex a, row.zero, ha, row.range, ?_, row.chord⟩
  rw [move_apex μ row.zero hz ha, row.center]
  exact (show h a * μ.real B = h a / (δ / μ.real B) * δ by field_simp).trans_le
    (mul_le_mul_of_nonneg_left row.cone (by positivity))

theorem Face.sharp (row : Face μ B F a h δ) (hw : 0 < μ.real B) (hd : 0 < δ)
    (ha : h a = 1) (eq : B = convexHull ℝ (insert a F)) :
    μ.real (convexHull ℝ (insert (0:E) F)) = δ := by
  have hz : 0 < h 0 := row.center.symm ▸ div_pos hd hw
  have hl := move_apex μ row.zero hz (show 0 < h a by rw [ha]; exact zero_lt_one)
  rw [← eq, ha, row.center] at hl
  apply mul_left_cancel₀ (show 1 / (δ / μ.real B) ≠ 0 by positivity)
  rw [← hl]
  field_simp

/-- LTTZ (2.2) and rigidity, conditional on the supporting heights and
the Brunn–Minkowski chord inequalities for their caps. Here f is the
ordinary fibre volume, C its value at zero. No base or fibre factorial
is absorbed into the measure. -/
theorem from_cones [Fintype ι] {w : ι → ℝ} {h : ι → E →ᵃ[ℝ] ℝ} {F : ι → Set E}
    {a : ι → E} {r : ℕ} {f : E → ℝ} {C : ℝ} (hn : 0 < finrank ℝ E)
    (hc : Convex ℝ B) (hi : (0:E) ∈ interior B) (hk : IsCompact B)
    (hw : 0 < μ.real B) (hd : 0 < δ) (hC : 0 < C)
    (rows : ∀ i, Face μ B (F i) (a i) (h i) δ)
    (wp : ∀ i, 0 < w i) (wn : ∑ i, w i = 1)
    (usc : UpperSemicontinuousOn f B) (hf : IntegrableOn f B μ)
    (support : ∀ y ∈ B, f y ≤ C * ((μ.real B / δ) * ∑ i, w i * h i y)^(r+1)) :
    let n := finrank ℝ E
    let lhs := ((n+r+1).factorial:ℝ) * ∫ x in B, f x ∂μ
    let rhs := (n.factorial:ℝ) * μ.real B * (μ.real B / δ)^(r+1) * ((r+1).factorial * C)
    lhs ≤ rhs ∧
    (lhs = rhs →
      (∀ i, h i (a i) = 1 ∧ B = convexHull ℝ (insert (a i) (F i)) ∧
        μ.real (convexHull ℝ (insert (0:E) (F i))) = δ) ∧
      (∀ y ∈ B, f y = C * ((μ.real B / δ) * ∑ i, w i * h i y)^(r+1)) ∧
      (1 < r+1 → ∀ y ∈ B, ∀ i, h i y = ∑ j, w j * h j y)) := by
  intro n lhs rhs
  let K := C * (μ.real B / δ)^(r+1)
  have kp : 0 < K := by unfold K; positivity
  have sus : UpperSemicontinuousOn (fun x => f x / K) B := by
    rw [upperSemicontinuousOn_iff_isClosed_hypograph hk.isClosed]
    simp only [le_div_iff₀ kp]
    exact ((upperSemicontinuousOn_iff_isClosed_hypograph hk.isClosed).mp usc).preimage
      (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  have sup (x) (hx : x ∈ B) : f x / K ≤ (∑ i, w i * h i x)^(r+1) := by
    rw [div_le_iff₀ kp]
    apply (support x hx).trans_eq
    unfold K
    rw [mul_pow]
    ring
  obtain ⟨le,eq⟩ := supported hn hc ⟨0,hi⟩ hk hw
    (fun i => (rows i).peak (interior_subset hi) hw hd) wp wn sus (hf.div_const K) sup
  let D : ℝ := (n+r+1).factorial
  have dp : 0 < D := by unfold D; exact_mod_cast Nat.factorial_pos (n+r+1)
  let t := (n.factorial:ℝ) * (r+1).factorial / D * μ.real B
  have id1 : (D*K) * (∫ x in B, f x / K ∂μ) = lhs := by
    rw [integral_div, mul_assoc, mul_div_cancel₀ _ kp.ne']
  have id2 : (D*K) * t = rhs := by
    change D * K * (((n.factorial:ℝ) * (r+1).factorial / D) * μ.real B) = rhs
    rw [← mul_assoc, mul_comm D, mul_assoc K D, mul_div_cancel₀ _ dp.ne']
    unfold rhs K
    ring
  refine ⟨id1.symm.trans_le ((mul_le_mul_of_nonneg_left le (mul_pos dp kp).le).trans_eq id2),
    fun e => ?_⟩
  obtain ⟨r1,r2,r3⟩ := eq (mul_left_cancel₀ (mul_pos dp kp).ne'
    (id1.trans (e.trans id2.symm)))
  refine ⟨fun i => ⟨(r1 i).1,(r1 i).2,(rows i).sharp hw hd (r1 i).1 (r1 i).2⟩,
    fun y hy => ?_, r3⟩
  apply ((div_eq_iff kp.ne').mp (r2 y hy)).trans
  unfold K
  rw [mul_pow]
  ring

end Hollow.Facet

assert_kernel_only Hollow.Facet.det_update
assert_kernel_only Hollow.Facet.move_apex
assert_kernel_only Hollow.Facet.closed_pyramid
assert_kernel_only Hollow.Facet.Face.peak
assert_kernel_only Hollow.Facet.Face.sharp
assert_kernel_only Hollow.Facet.from_cones
#print axioms Hollow.Facet.from_cones
