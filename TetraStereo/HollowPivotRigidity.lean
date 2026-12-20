module

public import TetraStereo.HollowContactEquality

@[expose] public section

/-! An extremal affine first moment admits a pivot whose apex coordinate is
one at every interior lattice mark where the initial height is at most one.
The pivot is chosen on the same face of the nonnegative affine functions. -/

noncomputable section
open Set MeasureTheory Module
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {S : Set (Space k × ℝ)} {Q U : Set (Space k)}

theorem pivot_preserving (fs : S.Finite) (qe : Q = convexHull ℝ (Prod.fst '' S))
    (hi : (0 : Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (ha : ∀ p ∈ S, p.2 ≤ a p.1) :
    ∃ b : Space k →ᵃ[ℝ] ℝ, b 0 = a 0 ∧ (∀ p ∈ S, p.2 ≤ b p.1) ∧
      (∫ x in Q, a x) ≤ (∫ x in Q, b x) ∧
      {p ∈ S | a p.1 = p.2} ⊆ {p ∈ S | b p.1 = p.2} ∧
      Submodule.span ℝ (Prod.fst '' {p ∈ S | b p.1 = p.2}) = ⊤ := by
  let candidates := {T : Set (Space k × ℝ) | ∃ b : Space k →ᵃ[ℝ] ℝ,
    b 0 = a 0 ∧ (∀ p ∈ S, p.2 ≤ b p.1) ∧ (∫ x in Q, a x) ≤ (∫ x in Q, b x) ∧
      {p ∈ S | a p.1 = p.2} ⊆ T ∧ T = {p ∈ S | b p.1 = p.2}}
  have fc : candidates.Finite := fs.powerset.subset (by
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact (fun _ h => h.1))
  have nc : candidates.Nonempty := ⟨_,a,rfl,ha,le_rfl,Subset.rfl,rfl⟩
  obtain ⟨_,⟨b,hb,hc,hd,hold,rfl⟩,mx⟩ := Set.exists_max_image candidates Set.ncard fc nc
  refine ⟨b,hb,hc,hd,hold,?_⟩
  by_contra sm
  obtain ⟨c,ec,sc,ic,big⟩ := pivot_step fs qe hi b hc sm
  exact (Set.ncard_lt_ncard big (fs.subset (fun _ h => h.1))).not_ge
    (mx _ ⟨c,ec.trans hb,sc,hd.trans ic,hold.trans big.1,rfl⟩)


theorem mark_lower (kp : 0 < k) (p : Simplex.LatticePolytope Q)
    (hi : (0:Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : 0 < a 0) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 * a 0 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y))
    (x : Space k) (lat : x ∈ Lattice k) (hx : x ∈ interior Q) :
    a 0 ≤ a x := by
  have he := AffineMap.lineMap_apply_one (k := ℝ) (0:Space k) x
  obtain ⟨s,hs,hm⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hx) |>.exists_gt
  have t := nn _ hm
  rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul] at t
  have px : 0 < a x := pos_of_mul_pos_right
    (show 0 < s*a x by nlinarith only [hs,a0,t]) (by linarith)
  let b := (a x)⁻¹ • a
  have one : b x = 1 := inv_mul_cancel₀ px.ne'
  have le := universal_at kp p lat hx b one (fun y hy => mul_nonneg (by positivity) (nn y hy))
  change _ * (∫ y in Q, (a x)⁻¹ * a y) ≤ _ at le
  rw [integral_const_mul,mul_left_comm,inv_mul_le_iff₀ px,mul_comm (a x)] at le
  have w := volume_positive p.compact ⟨_,hi⟩
  exact (mul_le_mul_iff_right₀ (by positivity :
    0 < ((k.factorial:ℝ)*volume.real Q)^2)).mp (high.trans le)

theorem contact_residual (fu : U.Finite) (qu : convexHull ℝ U = Q)
    (a b : Space k →ᵃ[ℝ] ℝ) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (keep : ∀ x ∈ U, a x = 0 → b x = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ y ∈ Q, 0 ≤ (a - t • b) y := by
  let bad := {x ∈ U | 0 < b x}
  have uq : U ⊆ Q := qu ▸ subset_convexHull ℝ U
  have ex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x ∈ bad, t ≤ a x / b x := by
    rcases bad.eq_empty_or_nonempty with h|h
    · exact ⟨1/2,by norm_num,by norm_num,by simp [h]⟩
    obtain ⟨x,⟨hx,hb⟩,mn⟩ := Set.exists_min_image bad (fun x => a x / b x)
      (fu.subset (fun _ m => m.1)) h
    have pa := (nn x (uq hx)).lt_of_ne (fun eq => hb.ne' (keep x hx eq.symm))
    have pos := div_pos pa hb
    obtain ⟨t,ht,lt⟩ := exists_between (lt_min zero_lt_one pos)
    exact ⟨t,ht,lt_of_lt_of_le lt (min_le_left _ _),fun y hy =>
      (lt.le.trans (min_le_right _ _)).trans (mn y hy)⟩
  obtain ⟨t,ht,lt,bd⟩ := ex
  have sub : U ⊆ (a - t • b) ⁻¹' Ici (0:ℝ) := by
    intro x hx
    change 0 ≤ a x - t * b x
    apply sub_nonneg.mpr
    rcases le_or_gt (b x) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (nn x (uq hx))
    exact (le_div_iff₀ h).mp (bd x ⟨hx,h⟩)
  refine ⟨t,ht,lt,?_⟩
  rw [← qu]
  exact fun _ hx => convexHull_min sub ((convex_Ici _).affine_preimage _) hx

end Hollow.Marked
assert_kernel_only Hollow.Marked.pivot_preserving
assert_kernel_only Hollow.Marked.mark_lower
assert_kernel_only Hollow.Marked.contact_residual
#print axioms Hollow.Marked.mark_lower

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {Q U : Set (Space k)}

theorem mark_preserved (kp : 0 < k) (fu : U.Finite)
    (lu : U ⊆ Lattice k) (qu : convexHull ℝ U = Q)
    (hi : (0:Space k) ∈ interior Q) (a b : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (b0 : b 0 = 1)
    (nn : ∀ x ∈ Q, 0 ≤ a x) (bn : ∀ x ∈ Q, 0 ≤ b x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y))
    (rise : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, b y))
    (keep : ∀ x ∈ U, a x = 0 → b x = 0) :
    ∀ x ∈ Lattice k, x ∈ interior Q → a x ≤ 1 → b x = 1 := by
  have p : Simplex.LatticePolytope Q := ⟨U,fu,lu,qu⟩
  obtain ⟨t,ht,lt,bd⟩ := contact_residual fu qu a b nn keep
  have eb := universal kp p hi b b0 bn
  let c := a - t • b
  have c0 : c 0 = 1-t := by change a 0-t*b 0 = _; rw [a0,b0,mul_one]
  have le : ((k.factorial:ℝ)*volume.real Q)^2*c 0 ≤
      ((k+1).factorial:ℝ)*(∫ y in Q, c y) := by
    have ai := a.continuous_of_finiteDimensional.continuousOn.integrableOn_compact
      (μ := volume) p.compact
    have bi : IntegrableOn (fun y => t*b y) Q volume :=
      (continuous_const.mul b.continuous_of_finiteDimensional).continuousOn.integrableOn_compact
        p.compact
    change _ ≤ _ * (∫ y in Q, a y - t*b y)
    rw [integral_sub ai bi,integral_const_mul,c0]
    linarith only [high,mul_le_mul_of_nonneg_left eb ht.le]
  intro x lat hx ax
  have lo := mark_lower kp p hi b (by rw [b0]; norm_num) bn
    (by rw [b0,mul_one];exact rise) x lat hx
  have up := mark_lower kp p hi c (by rw [c0];exact sub_pos.mpr lt) bd le x lat hx
  rw [c0] at up
  change 1-t ≤ a x-t*b x at up
  apply le_antisymm _ (b0 ▸ lo)
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [up,ax])

theorem contact_apex {y : Space k} (b : Space k →ᵃ[ℝ] ℝ) (b0 : b 0 = 1)
    (zero : ∀ x ∈ U, b x = 0) (shape : Q = convexHull ℝ (insert y U))
    (cone : (k.factorial:ℝ)*volume.real (convexHull ℝ (insert (0:Space k) U)) = 1)
    (nn : 0 ≤ b y) (hi : (0:Space k) ∈ Q) :
    b y = (k.factorial:ℝ)*volume.real Q := by
  have sub : insert y U ⊆ b ⁻¹' Iic (b y) := insert_subset (le_refl (b y))
    (fun x hx => (zero x hx).trans_le nn)
  have bd : b 0 ≤ b y :=
    convexHull_min sub ((convex_Iic _).affine_preimage b) (shape ▸ hi)
  have bp : 0 < b 0 := by rw [b0]; norm_num
  have move := Facet.move_apex volume zero bp (bp.trans_le bd)
  rw [shape,move,b0,div_one,mul_left_comm,cone,mul_one]

theorem simplex_rigid (kp : 0 < k) {U : Set (Space k)} (fu : U.Finite)
    (lu : U ⊆ Lattice k) (qu : convexHull ℝ U = Q)
    (hi : (0:Space k) ∈ interior Q) (a : Space k →ᵃ[ℝ] ℝ)
    (a0 : a 0 = 1) (nn : ∀ x ∈ Q, 0 ≤ a x)
    (high : ((k.factorial:ℝ)*volume.real Q)^2 ≤ ((k+1).factorial:ℝ)*(∫ y in Q, a y)) :
    ∃ y ∈ Lattice k, ∃ v : Fin k → Space k, (∀ i, v i ∈ U) ∧
      Q = convexHull ℝ (insert y (range v)) ∧
      |(edgeMatrix (Fin.cons (0:Space k) v)).det| = 1 ∧
      (edgeMatrix (Fin.cons y v)).det ≠ 0 ∧
      ∃ b : Space k →ᵃ[ℝ] ℝ, b 0 = 1 ∧ b y = (k.factorial:ℝ)*volume.real Q ∧
        (∀ i, b (v i) = 0) ∧ (∀ x ∈ Q, 0 ≤ b x) ∧
        (∀ x ∈ U, a x = 0 → b x = 0) ∧
        ∀ x ∈ Lattice k, x ∈ interior Q → a x ≤ 1 → b x = 1 := by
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
  obtain ⟨b,be,bd,bi,keep,sp⟩ := pivot_preserving fs qe hi a ha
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
  have hold (x) (hx : x ∈ U) (eq : a x = 0) : b x = 0 :=
    (keep (show (x,(0:ℝ)) ∈ {p ∈ S | a p.1 = p.2} from ⟨⟨x,hx,rfl⟩,eq⟩)).2
  have rise := high.trans (mul_le_mul_of_nonneg_left bi (Nat.cast_nonneg _))
  refine ⟨y,hy,v,fun i => tu (rt (e i).property),by rwa [vr],?_,?_,b,be.trans a0,
    contact_apex b (be.trans a0) (fun x hx => tz _ (rt hx)) shape cone
      (bn y (shape.symm ▸ subset_convexHull ℝ _ (mem_insert _ _))) (interior_subset hi),
    fun i => tz _ (rt (e i).property),bn,hold,
    mark_preserved kp fu lu qu hi a b a0 (be.trans a0) nn bn high rise hold⟩
  · rw [← simplex_mass,Fin.range_cons,vr,cone]
  apply abs_pos.mp
  rw [← simplex_mass,Fin.range_cons,vr,← shape]
  exact mul_pos (by positivity) pos


end Hollow.Marked
assert_kernel_only Hollow.Marked.mark_preserved
assert_kernel_only Hollow.Marked.contact_apex
assert_kernel_only Hollow.Marked.simplex_rigid
#print axioms Hollow.Marked.simplex_rigid

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {G : ℝ}

/-- At terminal equality the apex coordinate takes the same value at every
interior lattice point. This does not require integrality of the endpoints. -/
theorem terminal_pivot (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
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
      ∃ b : Space k →ᵃ[ℝ] ℝ, b 0 = 1 ∧ b y = G ∧ (∀ i, b (v i) = 0) ∧
        (∀ x ∈ Lattice k, x ∈ interior (base K) → b x = 1) ∧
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
  obtain ⟨U,fu,lu,qu⟩ := p
  obtain ⟨y,hy,v,hv,q,unit,det,b,b0,apex,bv,_,_,marks⟩ :=
    simplex_rigid kp fu lu qu ha h e nn (by rwa [eq,←vol])
  refine ⟨eq,y,hy,v,fun i => lu (hv i),q,unit,det,b,b0,apex.trans eq,bv,?_,l,u,z,lz,uz,row⟩
  intro x hx inner
  have le := (terminal_mass hk cv full hol hx inner).1
  exact marks x hx inner ((row x (interior_subset inner)).2.symm.trans_le le)

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_pivot
#print axioms Hollow.Marked.terminal_pivot
