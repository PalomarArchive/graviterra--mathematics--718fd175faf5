module

public import TetraStereo.HollowTerminal
public import TetraStereo.HollowTightProjection

@[expose] public section

/-! At equality in the universal marked first moment, select a basis of
the contacts before applying the sharp pyramid inequality. The base is
a lattice simplex whose cone from the marked origin has determinant one. -/
noncomputable section
open Set MeasureTheory Module
namespace Hollow.Marked
open Diameter Facet
variable {k : ℕ} {Q T : Set (Space k)}

theorem lattice_peak (p : Simplex.LatticePolytope Q) (hi : (0:Space k) ∈ interior Q)
    (h : Space k →ᵃ[ℝ] ℝ) : ∃ a ∈ Q, a ∈ Lattice k ∧ IsMaxOn h Q a := by
  obtain ⟨U,fu,lu,rfl⟩ := p
  have ne : U.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,convexHull_empty,interior_empty] at hi
    exact hi
  obtain ⟨a,ha,large⟩ := fu.isCompact.exists_isMaxOn ne
    h.continuous_of_finiteDimensional.continuousOn
  have g : U ⊆ h ⁻¹' Iic (h a) := fun _ hx => large hx
  exact ⟨a,subset_convexHull ℝ _ ha,lu ha,fun _ hx =>
    convexHull_min g ((convex_Iic _).affine_preimage h) hx⟩

theorem cone_flatten (x : Space k) (S : Set (Space k)) :
    convexHull ℝ (insert x (convexHull ℝ S)) = convexHull ℝ (insert x S) := by
  exact Subset.antisymm (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert _ _))
    (convexHull_mono (subset_insert _ _))) (convex_convexHull ℝ _))
      (convexHull_mono (insert_subset_insert (subset_convexHull ℝ S)))

theorem contact_equality (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (hi : (0:Space k) ∈ interior Q) (ft : T.Finite) (lat : T ⊆ Lattice k)
    (sub : T ⊆ Q) (sp : Submodule.span ℝ T = ⊤)
    (b : Space k →ᵃ[ℝ] ℝ) (b0 : b 0 = 1) (nn : ∀ y ∈ Q, 0 ≤ b y)
    (zero : ∀ y ∈ T, b y = 0)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, b y)) :
    ∃ a ∈ Lattice k, Q = convexHull ℝ (insert a T) ∧
      (k.factorial:ℝ)*volume.real (convexHull ℝ (insert (0:Space k) T)) = 1 := by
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
  obtain ⟨a,ha,za,large⟩ := lattice_peak p hi h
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
  obtain ⟨le,rigid⟩ := pyramid_moment kc cv ⟨_,hi⟩ hc hw peak.convex peak.nonempty peak.sub
    peak.apex peak.closed peak.zero peak.pos peak.range peak.volume peak.chord 0
  have eq : h a = 1 ∧ Q = convexHull ℝ (insert a (convexHull ℝ T)) := by
    apply rigid
    apply le_antisymm le
    simp only [Nat.add_zero,Nat.zero_add,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,
      show finrank ℝ (Space k) = k by simp [Space]]
    change _ ≤ ∫ x in Q, W⁻¹ * b x
    rw [integral_const_mul,le_inv_mul_iff₀ wp]
    refine le_trans ?_ ((div_le_iff₀' (by positivity : 0 < ((k+1).factorial:ℝ))).mpr high)
    unfold W
    exact le_of_eq (by ring)
  have vol := row.sharp hw (by positivity) eq.1 eq.2
  rw [cone_flatten] at vol
  exact ⟨a,za,eq.2.trans (cone_flatten a T),by rw [vol]; field_simp⟩

/-- Every maximizer of the universal first-moment bound has simplex domain.
The vertex list starts at the opposite apex. The other vertices form a
unimodular matrix at the marked origin. -/
theorem simplex_of_generators (kp : 0 < k) {U : Set (Space k)} (fu : U.Finite)
    (lu : U ⊆ Lattice k) (qu : convexHull ℝ U = Q)
    (hi : (0:Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y)) :
    ∃ y ∈ Lattice k, ∃ v : Fin k → Space k, (∀ i, v i ∈ U) ∧
      Q = convexHull ℝ (insert y (range v)) ∧
      |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1 ∧
      (edgeMatrix (Fin.cons y v)).det ≠ 0 := by
  have p : Simplex.LatticePolytope Q := ⟨U,fu,lu,qu⟩
  have pos := volume_positive p.compact ⟨_,hi⟩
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
  obtain ⟨R,rt,rs,li⟩ := exists_linearIndependent ℝ T
  have fr := fu.subset (rt.trans tu)
  have sr : Submodule.span ℝ R = ⊤ := rs.trans sp
  have lr := (rt.trans tu).trans lu
  obtain ⟨y,hy,shape,cone⟩ := contact_equality kp ⟨U,fu,lu,qu⟩ hi fr lr
    ((rt.trans tu).trans uq) sr b (be.trans a0) bn (fun x hx => tz x (rt hx))
    (high.trans (mul_le_mul_of_nonneg_left bi (Nat.cast_nonneg _)))
  let : Fintype R := fr.fintype
  let basis : Basis R ℝ (Space k) := Basis.mk li (by rw [Subtype.range_coe,sr])
  let e : Fin k ≃ R := Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis basis]; simp)
  let v : Fin k → Space k := fun i => e i
  have vr : range v = R := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  refine ⟨y,hy,v,fun i => tu (rt (e i).property),by rwa [vr],?_,?_⟩
  · rw [← simplex_mass,Fin.range_cons,vr,cone]
  apply abs_pos.mp
  rw [← simplex_mass,Fin.range_cons,vr,← shape]
  exact mul_pos (by positivity) pos

theorem universal_simplex (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (hi : (0:Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y)) :
    ∃ y ∈ Lattice k, ∃ v : Fin k → Space k, (∀ i, v i ∈ Lattice k) ∧
      Q = convexHull ℝ (insert y (range v)) ∧
      |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1 ∧
      (edgeMatrix (Fin.cons y v)).det ≠ 0 := by
  obtain ⟨U,fu,lu,qu⟩ := p
  obtain ⟨y,hy,v,hv,rest⟩ := simplex_of_generators kp fu lu qu hi a a0 nn high
  exact ⟨y,hy,v,fun i => lu (hv i),rest⟩

/-- At equality any affine function integral on the lattice generators
and at the mark is integral on the whole lattice. -/
theorem universal_integral (kp : 0 < k) {U : Set (Space k)} (fu : U.Finite)
    (lu : U ⊆ Lattice k) (qu : convexHull ℝ U = Q)
    (hi : (0:Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y))
    (b : Space k →ᵃ[ℝ] ℝ) (bz : ∃ z : ℤ, b 0 = z)
    (bu : ∀ x ∈ U, ∃ z : ℤ, b x = z) :
    ∀ x ∈ Lattice k, ∃ z : ℤ, b x = z := by
  obtain ⟨_,_,v,hv,_,unit,_⟩ := simplex_of_generators kp fu lu qu hi a a0 nn high
  let V : Fin (k+1) → Space k := Fin.cons (0:Space k) v
  have lat : ∀ i, V i ∈ Lattice k := by
    intro i
    cases i using Fin.cases with
    | zero => exact show (0:Space k) ∈ Lattice k from ⟨0,by ext; simp⟩
    | succ j => exact lu (hv j)
  have ht : ∀ i, ∃ z : ℤ, b (V i) = z := by
    intro i
    cases i using Fin.cases with
    | zero => exact bz
    | succ j => exact bu _ (hv j)
  intro x hx
  obtain ⟨m,z,hm,hz⟩ := integral_height V lat x hx b ht
  have ab : |(m:ℝ)| = 1 := (congrArg abs hm).trans unit
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ab with pos | neg
  · exact ⟨z,by simpa [pos] using hz⟩
  exact ⟨-z,by rw [Int.cast_neg]; rw [neg,neg_one_mul] at hz; exact neg_eq_iff_eq_neg.mp hz⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.simplex_of_generators
assert_kernel_only Hollow.Marked.universal_integral
#print axioms Hollow.Marked.universal_integral
assert_kernel_only Hollow.Marked.lattice_peak
assert_kernel_only Hollow.Marked.cone_flatten
assert_kernel_only Hollow.Marked.contact_equality
assert_kernel_only Hollow.Marked.universal_simplex
#print axioms Hollow.Marked.contact_equality
#print axioms Hollow.Marked.universal_simplex

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {G : ℝ}

/-- Equality at the terminal projection makes the base a lattice simplex,
with determinant one at the mark. Its two fibre endpoints vary affinely. -/
theorem terminal_simplex (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (kp : 0 < k) (p : Simplex.LatticePolytope (base K))
    (ha : (0:Space k) ∈ interior (base K))
    (eligible : (k.factorial:ℝ)*volume.real (base K) ≤ G ∨
      ∀ h : Space k →ᵃ[ℝ] ℝ, h 0 = 1 → (∀ x ∈ base K, 0 ≤ h x) →
        ((k+1).factorial:ℝ)*(∫ x in base K, h x) < G^2)
    (big : G^2 ≤ ((k+1).factorial:ℝ)*volume.real K) :
    (k.factorial:ℝ)*volume.real (base K) = G ∧
    ∃ y ∈ Lattice k, ∃ v : Fin k → Space k, (∀ i, v i ∈ Lattice k) ∧
      base K = convexHull ℝ (insert y (range v)) ∧
      |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1 ∧
      (edgeMatrix (Fin.cons y v)).det ≠ 0 ∧
      ∃ l u : Space k →ᵃ[ℝ] ℝ, ∃ z : ℤ, l 0 = z ∧ u 0 = (z:ℝ)+1 ∧
        ∀ x ∈ base K, fibre K x = {t | t 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x := by
  have lat : (0:Space k) ∈ Lattice k := ⟨0,by ext; simp⟩
  have eq := terminal_base hk cv full hol kp p lat ha eligible big
  have mark : First (base K) 0 G := eq ▸ universal kp p ha
  obtain ⟨l,u,z,lz,uz,row⟩ := terminal_rigid hk cv full hol lat ha mark big
  let h := u-l
  have e : h 0 = 1 := by change u 0-l 0 = 1; rw [lz,uz]; ring
  have nn : ∀ x ∈ base K, 0 ≤ h x := fun x hx =>
    le_trans (show 0 ≤ mass K x from measureReal_nonneg) (row x hx).2.le
  have vol : volume.real K = ∫ y in base K, h y := by
    rw [fubini hk]
    exact setIntegral_congr_fun p.compact.measurableSet fun x hx => (row x hx).2
  obtain ⟨y,hy,v,hv,q,unit,det⟩ := universal_simplex kp p ha h e nn (by rwa [eq,←vol])
  exact ⟨eq,y,hy,v,hv,q,unit,det,l,u,z,lz,uz,row⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_simplex
#print axioms Hollow.Marked.terminal_simplex

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {S : Set (Space k × Space 1)}

/-- If an affine upper endpoint is integral at the mark then it is integral
on the whole lattice. Apply this to the negative coordinate for the lower
endpoint. Tight projected generators need not be distinct. -/
theorem universal_cap_integral (kp : 0 < k) (fs : S.Finite)
    (lat : ∀ p ∈ S, p.1 ∈ Lattice k ∧ p.2 ∈ Lattice 1) (ke : K = convexHull ℝ S)
    (hi : (0:Space k) ∈ interior (base K)) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (nn : ∀ x ∈ base K, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real (base K))^2 ≤
      ((k+1).factorial:ℝ)*(∫ y in base K, a y))
    (f : Space 1 →ₗ[ℝ] ℝ) (hf : ∀ y ∈ Lattice 1, ∃ z : ℤ, f y = z)
    (b : Space k →ᵃ[ℝ] ℝ) (bz : ∃ z : ℤ, b 0 = z)
    (bound : ∀ x, ∀ y ∈ fibre K x, f y ≤ b x)
    (sharp : ∀ x ∈ base K, ∃ y ∈ fibre K x, f y = b x) :
    ∀ x ∈ Lattice k, ∃ z : ℤ, b x = z := by
  let F : Space k × Space 1 →ₗ[ℝ] Space k × ℝ := LinearMap.id.prodMap f
  let T := {p ∈ F '' S | b p.1 = p.2}
  have sub : S ⊆ K := ke.symm ▸ subset_convexHull ℝ S
  have bound' : ∀ p ∈ F '' S, p.2 ≤ b p.1 := by
    rintro _ ⟨p,hp,rfl⟩
    exact bound p.1 p.2 (sub hp)
  have FT : T.Finite := (fs.image F).subset (fun _ m => m.1)
  have baseEq : convexHull ℝ (Prod.fst '' T) = base K := by
    apply Subset.antisymm
    · have cv : Convex ℝ K := ke.symm ▸ convex_convexHull ℝ S
      refine convexHull_min ?_ (cv.linear_image (LinearMap.fst ℝ _ _))
      rintro _ ⟨_,⟨⟨p,hp,rfl⟩,_⟩,rfl⟩
      exact ⟨p,sub hp,rfl⟩
    intro x hx
    obtain ⟨y,hy,eq⟩ := sharp x hx
    have mem : F (x,y) ∈ convexHull ℝ (F '' S) := by
      rw [← F.image_convexHull,← ke]
      exact mem_image_of_mem F (show (x,y) ∈ K from hy)
    exact Roof.tight_projection bound' mem eq
  refine universal_integral kp (FT.image _) ?_ baseEq hi a a0 nn high b bz ?_
  · rintro _ ⟨_,⟨⟨p,hp,rfl⟩,_⟩,rfl⟩
    exact (lat p hp).1
  rintro _ ⟨_,⟨⟨p,hp,rfl⟩,eq⟩,rfl⟩
  rw [eq]
  exact hf _ (lat p hp).2

end Hollow.Marked
assert_kernel_only Hollow.Marked.universal_cap_integral
#print axioms Hollow.Marked.universal_cap_integral
