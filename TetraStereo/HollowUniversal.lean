module

public import TetraStereo.HollowIntegralVolume
public import TetraStereo.HollowMarkedLift
public import TetraStereo.HollowPivot

@[expose] public section

/-! Universal first moments over lattice polytopes, at the zero mark. -/
noncomputable section
open Set MeasureTheory Module
namespace Hollow.Marked
open Diameter Facet
variable {k : ℕ} {Q T : Set (Space k)}

theorem volume_positive (hc : IsCompact Q) (hi : (interior Q).Nonempty) :
    0 < volume.real Q :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset)).ne' hc.measure_lt_top.ne

theorem contact_cone (ft : T.Finite) (lat : T ⊆ Lattice k)
    (sp : Submodule.span ℝ T = ⊤) :
    1 / (k.factorial:ℝ) ≤ volume.real (convexHull ℝ (insert (0:Space k) (convexHull ℝ T))) := by
  let B := convexHull ℝ (insert (0:Space k) T)
  have bc : IsCompact B := (ft.insert _).isCompact_convexHull ℝ
  have bi : (interior B).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    apply SetLike.coe_injective
    rw [affineSpan_insert_zero,sp]
    rfl
  have bz : Simplex.LatticePolytope B :=
    ⟨insert 0 T,ft.insert _,insert_subset (show (0:Space k) ∈ Lattice k from
      ⟨0,by ext; simp⟩) lat,rfl⟩
  obtain ⟨n,eq⟩ := normalized_integer bz
  have pos : 0 < (n:ℝ) := eq ▸ mul_pos (by positivity) (volume_positive bc bi)
  have pn : 0 < n := by exact_mod_cast pos
  have vb : 1 / (k.factorial:ℝ) ≤ volume.real B := by
    rw [div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ)),mul_comm,eq]
    exact_mod_cast (show 1 ≤ n from pn)
  have sub : B ⊆ convexHull ℝ (insert (0:Space k) (convexHull ℝ T)) :=
    convexHull_mono (insert_subset_insert (subset_convexHull ℝ T))
  have back : convexHull ℝ (insert (0:Space k) (convexHull ℝ T)) ⊆ B :=
    convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (convexHull_mono (subset_insert _ _))) (convex_convexHull ℝ _)
  rwa [Subset.antisymm back sub]

theorem contact_bound (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (hi : (0:Space k) ∈ interior Q) (ft : T.Finite) (lat : T ⊆ Lattice k)
    (sub : T ⊆ Q) (sp : Submodule.span ℝ T = ⊤)
    (b : Space k →ᵃ[ℝ] ℝ) (b0 : b 0 = 1) (nn : ∀ y ∈ Q, 0 ≤ b y)
    (zero : ∀ y ∈ T, b y = 0) :
    ((k+1).factorial:ℝ) * (∫ y in Q, b y) ≤ ((k.factorial:ℝ)*volume.real Q)^2 := by
  have kc : 0 < finrank ℝ (Space k) := by simpa [Space] using kp
  have nt : T.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,Submodule.span_empty] at sp
    have eq := congrArg (fun M : Submodule ℝ (Space k) => finrank ℝ M) sp
    simp only [finrank_bot,finrank_top] at eq
    exact kc.ne eq
  have hc := p.compact
  have cv := p.convex
  have hw := volume_positive hc ⟨_,hi⟩
  let W := (k.factorial:ℝ)*volume.real Q
  have wp : 0 < W := mul_pos (by positivity) hw
  let h : Space k →ᵃ[ℝ] ℝ := W⁻¹ • b
  have hn (x) (hx : x ∈ Q) : 0 ≤ h x := mul_nonneg (inv_nonneg.mpr wp.le) (nn x hx)
  obtain ⟨a,ha,large⟩ := hc.exists_isMaxOn ⟨_,interior_subset hi⟩
    h.continuous_of_finiteDimensional.continuousOn
  have hz : ∀ x ∈ convexHull ℝ T, h x = 0 := by
    have g : T ⊆ h ⁻¹' ({0} : Set ℝ) := by
      intro x hx
      change W⁻¹*b x = 0
      rw [zero x hx,mul_zero]
    exact fun _ hx => convexHull_min g ((convex_singleton (0:ℝ)).affine_preimage h) hx
  have row : Face volume Q (convexHull ℝ T) a h (1/(k.factorial:ℝ)) := by
    refine ⟨ft.isCompact_convexHull ℝ,convex_convexHull ℝ _,nt.convexHull,
      convexHull_min sub cv,ha,hz,?_,fun x hx => ⟨hn x hx,large hx⟩,
      contact_cone ft lat sp,chord_of_nested (nested_volume kp) hc cv hw hn ha⟩
    change W⁻¹*b 0 = _
    simp only [b0,mul_one,W,one_mul,mul_inv_rev,div_eq_mul_inv,mul_comm]
  have peak := row.peak (interior_subset hi) hw (by positivity)
  have le := (pyramid_moment kc cv ⟨_,hi⟩ hc hw peak.convex peak.nonempty peak.sub
    peak.apex peak.closed peak.zero peak.pos peak.range peak.volume peak.chord 0).1
  simp only [Nat.add_zero,Nat.zero_add,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,
    show finrank ℝ (Space k) = k by simp [Space]] at le
  change (∫ x in Q, W⁻¹ * b x) ≤ _ at le
  rw [integral_const_mul,inv_mul_le_iff₀ wp] at le
  refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ ((k+1).factorial:ℝ))).trans ?_
  unfold W
  field_simp
  exact le_of_eq (by ring)

/-- The normalized first moment at any lattice mark translated to zero.
The base need not have a unique interior lattice point. -/
theorem universal (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (hi : (0:Space k) ∈ interior Q) :
    First Q 0 ((k.factorial:ℝ)*volume.real Q) := by
  intro a a0 nn
  obtain ⟨U,fu,lu,qu⟩ := p
  let S := (fun x : Space k => (x,(0:ℝ))) '' U
  have fs : S.Finite := fu.image _
  have qe : Q = convexHull ℝ (Prod.fst '' S) := by
    unfold S
    rw [image_image]
    simpa using qu.symm
  have ha : ∀ p ∈ S, p.2 ≤ a p.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact nn x (qu ▸ subset_convexHull ℝ U hx)
  obtain ⟨b,be,bd,bi,sp⟩ := pivot fs qe hi a ha
  let T := Prod.fst '' {p ∈ S | b p.1 = p.2}
  have tu : T ⊆ U := by
    rintro _ ⟨p,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩
    exact hx
  have tz : ∀ y ∈ T, b y = 0 := by
    rintro _ ⟨p,⟨⟨x,_,rfl⟩,e⟩,rfl⟩
    exact e
  have uq : U ⊆ Q := qu ▸ subset_convexHull ℝ U
  have bn : ∀ y ∈ Q, 0 ≤ b y := by
    have g : U ⊆ b ⁻¹' Ici (0:ℝ) :=
      fun x hx => bd _ (show (x,(0:ℝ)) ∈ S from ⟨x,hx,rfl⟩)
    rw [← qu]
    exact fun _ hx => convexHull_min g ((convex_Ici _).affine_preimage b) hx
  exact (mul_le_mul_of_nonneg_left bi (by positivity : 0 ≤ ((k+1).factorial:ℝ))).trans
    (contact_bound kp ⟨U,fu,lu,qu⟩ hi (fu.subset tu) (tu.trans lu) (tu.trans uq) sp b (be.trans a0) bn tz)

end Hollow.Marked
assert_kernel_only Hollow.Marked.volume_positive
assert_kernel_only Hollow.Marked.contact_cone
assert_kernel_only Hollow.Marked.contact_bound
assert_kernel_only Hollow.Marked.universal
#print axioms Hollow.Marked.universal

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q : Set (Space k)} {a : Space k} {G : ℝ}

/-- Transport the first-moment estimate to any interior lattice point. -/
theorem universal_at (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (lat : a ∈ Lattice k) (hi : a ∈ interior Q) :
    First Q a ((k.factorial:ℝ)*volume.real Q) := by
  let B := (a + ·) ⁻¹' Q
  have bi : (0:Space k) ∈ interior B := by
    apply preimage_interior_subset_interior_preimage (continuous_const.add continuous_id')
    change a + 0 ∈ interior Q
    rwa [add_zero]
  have bp : Simplex.LatticePolytope B := by
    obtain ⟨S,fs,ls,eq⟩ := p
    let e := (AffineEquiv.constVAdd ℝ (Space k) (-a)).toAffineMap
    refine ⟨e '' S,fs.image _,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change -a + x ∈ Lattice k
      rw [add_comm,← sub_eq_add_neg]
      exact Simplex.lattice_sub (ls hx) lat
    rw [← e.image_convexHull,eq]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change a + (-a + y) ∈ Q
      simpa using hy
    intro hx
    exact ⟨a+x,hx,show -a + (a+x) = x by abel⟩
  intro h he nn
  let b := h.comp (AffineEquiv.constVAdd ℝ (Space k) a).toAffineMap
  have eq : b 0 = 1 := by change h (a+0) = 1; rwa [add_zero]
  have z := universal kp bp bi b eq (fun x hx => nn _ hx)
  change ((k+1).factorial:ℝ)*(∫ x in (a + ·) ⁻¹' Q, h (a+x)) ≤
    ((k.factorial:ℝ)*volume.real ((a + ·) ⁻¹' Q))^2 at z
  rwa [(measurePreserving_add_left volume a).setIntegral_preimage_emb
    (measurableEmbedding_addLeft a) h Q,measureReal_def,measure_preimage_add] at z

/-- The small-volume condition initializes the marked invariant. -/
theorem first_of_small (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (lat : a ∈ Lattice k) (hi : a ∈ interior Q)
    (small : (k.factorial:ℝ)*volume.real Q ≤ G) : First Q a G := by
  intro h he nn
  exact (universal_at kp p lat hi h he nn).trans (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) small 2)

/-- The constant affine function controls the effective denominator. -/
theorem First.denominator (kp : 2 ≤ k) (g : 6 ≤ G) (m : First Q a G) :
    3 * max G ((k.factorial:ℝ)*volume.real Q) ≤ G^2 := by
  have le := m (AffineMap.const ℝ (Space k) 1) rfl (fun _ _ => zero_le_one)
  change ((k+1).factorial:ℝ) * (∫ _ in Q, (1:ℝ)) ≤ G^2 at le
  rw [setIntegral_const,smul_eq_mul,mul_one,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,mul_assoc] at le
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  have two : (2:ℝ) ≤ k := by exact_mod_cast kp
  exact max_le (by nlinarith) ((mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ k+1)
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)).trans le)

end Hollow.Marked
assert_kernel_only Hollow.Marked.universal_at
assert_kernel_only Hollow.Marked.first_of_small
assert_kernel_only Hollow.Marked.First.denominator
#print axioms Hollow.Marked.universal_at
