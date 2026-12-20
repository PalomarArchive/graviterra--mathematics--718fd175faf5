module

public import TetraStereo.HollowOneSection
public import TetraStereo.HollowStrictMark
public import TetraStereo.HollowRealAppend
public import TetraStereo.HollowSubgraph

@[expose] public section

/-! The affine subgraph over an appended interval has two fibre
coordinates. Applying the marked lift to this actual convex body
certifies the next rank without assuming a section inequality. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {K : Set (Space k × Space d)} {B : Set (Space k × ℝ)}
  {G z p q : ℝ}

theorem transfer (kp : 0 < k) (hk : IsCompact B) (cv : Convex ℝ B)
    (poly : Simplex.LatticePolytope (Prod.fst '' B))
    (hi : (0:Space k) ∈ interior (Prod.fst '' B))
    (mark : First (Prod.fst '' B) 0 G) (gp : 0 < G)
    (lo : 1/G < p) (pq : p ≤ q) (up : q ≤ 1)
    (e : {t : ℝ | ((0:Space k),t) ∈ B} = Icc (z-p) (z+q))
    (h : (Space k × ℝ) →ᵃ[ℝ] ℝ) (hz : h (0,z) = 1) (nn : ∀ y ∈ B, 0 ≤ h y) :
    ((k+2).factorial:ℝ) * (∫ y in B, h y) < (G*(G+1))^2 := by
  have pp := (one_div_pos.mpr gp).trans lo
  have pos := pp.trans_le pq
  have gr := graphBody_base nn
  have mem : ∀ t ∈ Icc (z-p) (z+q), 0 ≤ h (0,t) := by
    rw [← e]
    exact fun t ht => nn _ ht
  have ma : 0 < mass (graphBody B h) 0 := by
    rw [graphBody_mass hk nn,e]
    have ct : Continuous (fun t : ℝ => h (0,t)) :=
      h.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id')
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono mem)
      (ct.continuousOn.integrableOn_compact isCompact_Icc)).mpr
    have op : IsOpen ({t : ℝ | 0 < h (0,t)} ∩ Ioo (z-p) (z+q)) :=
      (isOpen_lt continuous_const ct).inter isOpen_Ioo
    refine (op.measure_pos volume ⟨z,show 0 < h (0,z) by rw [hz]; norm_num,
      sub_lt_self _ pp,lt_add_of_pos_right _ pos⟩).trans_le (measure_mono ?_)
    exact fun t ht => ⟨(show 0 < h (0,t) from ht.1).ne',Ioo_subset_Icc_self ht.2⟩
  have wp := mul_pos (show (0:ℝ) < k.factorial by positivity)
    (volume_positive poly.compact ⟨_,hi⟩)
  have lifted := lift (j := 1) (graphBody_compact hk h) (graphBody_convex cv h)
    kp (by rwa [gr]) ma wp (by rw [gr]) gp.le
    (by rw [gr]; exact universal kp poly hi) (by rwa [gr])
  rw [graphBody_volume hk nn,graphBody_mass hk nn,e,pow_one] at lifted
  apply HighCheck.strict_slice gp (le_max_left _ ((k.factorial:ℝ)*volume.real (Prod.fst '' B)))
    lo pq up h hz (mem _ (left_mem_Icc.mpr (by linarith)))
  simpa only [show ((1+1).factorial:ℝ) = 2 by norm_num] using lifted

end Hollow.Marked
assert_kernel_only Hollow.Marked.transfer
#print axioms Hollow.Marked.transfer

namespace Hollow.Marked
open Diameter
variable {k d : ℕ} {K : Set (Space k × Space d)}

theorem six_le (kp : 2 ≤ k) : 6 ≤ f 1 k := by
  induction k, kp using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    rw [f.eq_2]
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- For a large hollow body in split coordinates, a nonterminal mark
of any positive rank extends if no higher proper extension is small. -/
theorem advance {S : Set (Space k × Space d)} (fs : S.Finite)
    (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice d)
    (ke : K = convexHull ℝ S) (kp : 1 ≤ k) (hd : 2 ≤ d)
    (full : (interior K).Nonempty) (hol : Disjoint (Lattice k ×ˢ Lattice d) (interior K))
    (el : Eligible (base K) 0) (higher : LargeExtensions K (f 1 k))
    (big : (f 1 (k+d-1):ℝ)^2 ≤ ((k+d).factorial:ℝ)*volume.real K) :
    ∃ u : (Space k × Space d) →ₗ[ℝ] Space (k+1),
      u '' (Lattice k ×ˢ Lattice d) = Diameter.Lattice (k+1) ∧
      ∃ a, Eligible (u '' K) a := by
  have hk : IsCompact K := by rw [ke]; exact fs.isCompact_convexHull ℝ
  have cv : Convex ℝ K := by rw [ke]; exact convex_convexHull ℝ _
  have poly : Simplex.LatticePolytope (base K) := by
    refine ⟨Prod.fst '' S,fs.image _,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (lat x hx).1
    unfold base
    rw [ke]
    exact ((LinearMap.fst ℝ (Space k) (Space d)).image_convexHull S).symm
  have first := el.first (by omega) poly
  have gp : (0:ℝ) < f 1 k := by exact_mod_cast Simplex.f_positive zero_lt_one k
  rw [show k+d-1 = k+(d-1) by omega,← compose] at big
  have h : Disjoint (Lattice d) (interior (fibre K 0)) := by
    rw [fibre_interior cv full el.2.1,disjoint_left]
    exact fun x hx hx' => disjoint_left.mp hol (show ((0:Space k),x) ∈ Lattice k ×ˢ Lattice d
      from ⟨el.1,hx⟩) hx'
  have nw : ¬ WidthAt (fibre K 0)
      (1+2/max (f 1 k:ℝ) ((k.factorial:ℝ)*volume.real (base K))) := by
    rcases kp.eq_or_lt with e|ge
    · subst k
      norm_num [f] at first ⊢
      simpa using one_narrow hd hk cv full h poly el.2.1 first higher big
    exact section_narrow ge hd hk cv full h poly el.2.1 (six_le ge) first higher big
  have wp := mul_pos (show (0:ℝ) < k.factorial by positivity)
    (volume_positive poly.compact ⟨_,el.2.1⟩)
  obtain ⟨l,hl,alt⟩ := narrow_interval fs lat ke el.2.1 wp (le_max_right _ _) nw gp
  obtain ⟨z,p,q,lo,pq,up,e⟩ :=
    alt.resolve_left (long_interval hd kp hk cv full poly el.2.1 gp first higher l hl).not_ge
  have inside := realAppend_mark cv full el.2.1 l hl gp lo pq z e
  have b := realAppend_base K l
  have step := transfer (by omega : 0 < k) (realAppend_compact hk l)
    (realAppend_convex cv l) (by rwa [b]) (by rw [b]; exact el.2.1)
    (by rwa [b]) gp lo pq up ((realAppend_fibre K l 0).trans e)
  obtain ⟨u,hu,a,ha,hi,strict⟩ := realAppend_strict l hl z inside step
  refine ⟨u,hu,a,ha,hi,Or.inr ?_⟩
  rw [f.eq_2,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact strict

end Hollow.Marked
assert_kernel_only Hollow.Marked.six_le
assert_kernel_only Hollow.Marked.advance
#print axioms Hollow.Marked.advance
