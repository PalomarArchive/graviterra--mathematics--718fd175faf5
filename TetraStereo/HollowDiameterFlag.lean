module

public import TetraStereo.HollowDiameterSplit
public import TetraStereo.HollowFubiniCone

@[expose] public section

/-! Projection estimates in standard lattice coordinates.
A scale includes its endpoint, since a hollow body may touch the lattice. -/

open Set MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter

variable {d n : ℕ} {K : Set (Space (n+1))} {e : Auto (n+1)}
  {B : Set (Space n × ℝ)} {L s t : ℝ} {P : Set (Space d)}

def CanShrink (P : Set (Space d)) (t : ℝ) : Prop :=
  ∃ z : Space d, Disjoint (Lattice d) (interior (z +ᵥ (t • P)))

theorem shrink_iff (tp : 0 < t) (cv : Convex ℝ P) (full : (interior P).Nonempty) :
    CanShrink P t ↔ t ≤ Chord.radius (Lattice d) P := by
  constructor
  · rintro ⟨z,hz⟩
    by_contra! h
    obtain ⟨x,hx,lat⟩ := (Chord.interior_cover periodic full cv h).2 z
    rw [interior_vadd,interior_smul₀ tp.ne'] at hz
    exact disjoint_left.mp hz lat ⟨_,⟨x,hx,rfl⟩,rfl⟩
  · intro h
    obtain ⟨z,hz⟩ := Chord.hollow_translate periodic tp h
    refine ⟨z,?_⟩
    rw [interior_vadd,interior_smul₀ tp.ne']
    apply disjoint_left.mpr
    rintro _ lat ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hz x hx lat

theorem level_bound (cv : Convex ℝ B) (lp : 0 < L)
    (att : (Chord.level B L).Nonempty)
    (lift : ∀ v ∈ Lattice n, v ≠ 0 → Chord.liftBound B v L) (t : ℝ) :
    Bound (Chord.level B t) (max L (2*L - 2*t)) := by
  obtain ⟨x,hx⟩ := att
  rintro v hv nz r ⟨a,ha,b,hb,eq⟩
  change a - b = r • v at eq
  rw [sub_eq_iff_eq_add.mp eq,add_comm] at ha
  exact Chord.diameter cv lp hx (lift v hv nz) hb ha

theorem base_bound (cv : Convex ℝ B) (lp : 0 < L)
    (att : (Chord.level B L).Nonempty)
    (lift : ∀ v ∈ Lattice n, v ≠ 0 → Chord.liftBound B v L) :
    Bound (Prod.fst '' B) (2*L) := by
  simpa only [Chord.level_zero,mul_zero,sub_zero,max_eq_right (show L ≤ 2*L by linarith)]
    using level_bound cv lp att lift 0

theorem Split.drop (h : Split K e L B) :
    Chord.radius (Lattice (n+1)) K ≤ Chord.radius (Lattice n) (Prod.fst '' B) + 1/L := by
  obtain ⟨x,hx⟩ := h.attained
  rw [← h.radius]
  exact Chord.radius_step h.convex h.full hx h.pos periodic

theorem Split.shrink (h : Split K e L B) (can : CanShrink K t) (sp : 0 < s)
    (st : s ≤ t - 1/L) : CanShrink (Prod.fst '' B) s := by
  have tp := sp.trans_le (st.trans (sub_le_self _ (div_pos zero_lt_one h.pos).le))
  have cv : Convex ℝ K := by
    have z := h.convex.linear_image (adapted e).symm.toLinearMap
    change Convex ℝ ((adapted e).symm '' B) at z
    rwa [h.image,image_image,show (fun x => (adapted e).symm (adapted e x)) = id
      from funext (LinearEquiv.symm_apply_apply _),image_id] at z
  have full : (interior K).Nonempty := by
    have z := h.full
    rw [h.image,← adapted_interior] at z
    exact z.of_image
  have lower := ((shrink_iff tp cv full).mp can).trans h.drop
  apply (shrink_iff sp (h.convex.linear_image (LinearMap.fst ℝ _ _))
    ((h.full.image Prod.fst).mono (isOpenMap_fst.image_interior_subset B))).mpr
  exact st.trans (sub_le_iff_le_add.mpr lower)

theorem Split.base_bound (h : Split K e L B) : Bound (Prod.fst '' B) (2*L) :=
  Diameter.base_bound h.convex h.pos h.attained h.lift

theorem Split.volume_bound (h : Split K e L B) :
    volume.real K ≤ L * volume.real (Prod.fst '' B) := by
  rw [measureReal_def,← h.mass,mul_comm]
  exact Chord.cylinder_bound h.convex h.compact h.pos.le h.hmax

theorem Split.cone (h : Split K e L B) :
    volume.real (Prod.fst '' B) * L / ((n:ℝ)+1) ≤ volume.real K := by
  obtain ⟨x,hx⟩ := h.attained
  rw [measureReal_def,measureReal_def,← h.mass]
  simpa [Space,measureReal_def] using Chord.cone_bound h.convex h.compact h.pos hx h.hmax

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.shrink_iff
assert_kernel_only Hollow.Diameter.level_bound
assert_kernel_only Hollow.Diameter.base_bound
assert_kernel_only Hollow.Diameter.Split.drop
assert_kernel_only Hollow.Diameter.Split.shrink
assert_kernel_only Hollow.Diameter.Split.base_bound
assert_kernel_only Hollow.Diameter.Split.volume_bound
assert_kernel_only Hollow.Diameter.Split.cone
#print axioms Hollow.Diameter.Split.shrink
#print axioms Hollow.Diameter.Split.base_bound
#print axioms Hollow.Diameter.Split.volume_bound
#print axioms Hollow.Diameter.Split.cone

namespace Hollow.Diameter
open scoped Pointwise

variable {d n : ℕ} {K : Set (Space (n+1))} {Q : Set (Space n)}
  {L s t : ℝ} {P : Set (Space d)}

/-- The base at an intermediate step need not itself be hollow.
Consequently this relation has no lattice avoidance requirement. -/
structure Stage (K : Set (Space (n+1))) (L : ℝ) (Q : Set (Space n)) : Prop where
  pos : 0 < L
  bound : Bound K L
  attained : ∃ v : Space (n+1), Primitive v ∧ L • v ∈ K - K
  projected : ∃ g : Space (n+1) →ₗ[ℝ] Space n, g '' K = Q ∧ g '' Lattice (n+1) = Lattice n
  compact : IsCompact Q
  convex : Convex ℝ Q
  full : (interior Q).Nonempty
  base_bound : Bound Q (2*L)
  drop : Chord.radius (Lattice (n+1)) K ≤ Chord.radius (Lattice n) Q + 1/L
  volume : volume.real K ≤ L * volume.real Q
  diameter : MeasureTheory.volume.real K ≤ L^(n+1)
  torus : ∀ T : ℝ, L ≤ T → ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ Chord.radius (Lattice (n+1)) K*T →
    (j:ℝ)*MeasureTheory.volume.real K ≤ T^(n+1)

theorem stage (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty) :
    ∃ L : ℝ, ∃ Q : Set (Space n), Stage K L Q := by
  obtain ⟨l,hl,b,v,hv,hv'⟩ := peak (by omega) hk full
  obtain ⟨f,hf,hz⟩ := adapt hv 0
  let a := adapted f
  let B := a '' K
  let q := Prod.fst '' B
  have av : a v = (0,1) := by
    apply (join n).injective
    rw [show join n (a v) = f v by simp [a,adapted],hz]
    ext i
    cases i using Fin.cases <;> simp [join_zero,join_succ]
  have bk : IsCompact B := hk.image a.toContinuousLinearEquiv.continuous
  have bc : Convex ℝ B := cv.linear_image a.toLinearMap
  have bi : (interior B).Nonempty := by
    rw [show B = adapted f '' K from rfl,← adapted_interior]
    exact full.image _
  have atL : (Chord.level B l).Nonempty := by
    obtain ⟨x,hx,y,hy,eq⟩ := hv'
    change x-y = l • v at eq
    have ez : a x - a y = (0,l) := by rw [← map_sub,eq,map_smul,av];simp
    refine ⟨(a y).1,(a y).2,mem_image_of_mem _ hy,x,hx,?_⟩
    rw [sub_eq_iff_eq_add.mp ez]
    exact Prod.ext (zero_add _) (add_comm _ _)
  have lift : ∀ w ∈ Lattice n, w ≠ 0 → Chord.liftBound B w l := by
    intro w hw nw k r hr
    exact adapted_bound hf b (w,k) ⟨hw,k,rfl⟩ (fun h => nw (congrArg Prod.fst h)) r hr
  have upper : ∀ t, (Chord.level B t).Nonempty → t ≤ l := by
    rintro t ⟨u,r,lo,hi⟩
    refine adapted_bound hf b (0,1) ⟨⟨0,by ext; simp⟩,1,by simp⟩ (by simp) t ?_
    refine ⟨_,hi,_,lo,?_⟩
    ext <;> simp
  refine ⟨l,q,hl,b,⟨v,hv,hv'⟩,?_,bk.image continuous_fst,
    bc.linear_image (LinearMap.fst ℝ _ _),(bi.image Prod.fst).mono
      (isOpenMap_fst.image_interior_subset B),base_bound bc hl atL lift,?_,?_,
    volume_bound cv full b hl,fun T le j hj count => torus cv full b hl le hj count⟩
  · refine ⟨(LinearMap.fst ℝ (Space n) ℝ).comp a.toLinearMap,?_,?_⟩
    · unfold q B
      rw [image_image]
      rfl
    · change (fun x => Prod.fst (adapted f x)) '' Lattice (n+1) = _
      rw [← image_image,adapted_lattice hf]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩
        exact hx.1
      · exact fun x hx => ⟨(x,0),⟨hx,0,by simp⟩,rfl⟩
  · obtain ⟨x,hx⟩ := atL
    refine le_trans ?_ (Chord.radius_step bc bi hx hl periodic)
    refine le_csInf (Chord.scales_nonempty (Chord.periodic_grid periodic) bi) ?_
    intro r hr
    refine Chord.radius_le ⟨hr.1,fun z => ?_⟩
    obtain ⟨_,⟨p,hp,rfl⟩,mem⟩ := hr.2 (a z)
    exact ⟨p,hp,(adapted_grid hf _).mp (by rwa [map_add,map_smul])⟩
  · rw [measureReal_def,← adapted_mass hf K,mul_comm]
    exact Chord.cylinder_bound bc bk hl.le upper

theorem Stage.shrink (h : Stage K L Q) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (can : CanShrink K t) (sp : 0 < s) (st : s ≤ t - 1/L) : CanShrink Q s := by
  have tp := sp.trans_le (st.trans (sub_le_self _ (div_pos zero_lt_one h.pos).le))
  exact (shrink_iff sp h.convex h.full).mpr (st.trans
    (sub_le_iff_le_add.mpr (((shrink_iff tp cv full).mp can).trans h.drop)))

/-- A genuine chain of lattice projections down to dimension zero.
No rank is assumed hollow except where explicitly supplied by the caller. -/
def Chain (P : Set (Space d)) (X : ∀ m, Set (Space m)) (J : ℕ → ℝ) : Prop :=
  X d = P ∧ ∀ m, m < d → Stage (X (m+1)) (J (m+1)) (X m)

theorem chain (hk : IsCompact P) (cv : Convex ℝ P) (full : (interior P).Nonempty) :
    ∃ X : ∀ m, Set (Space m), ∃ J, Chain P X J := by
  induction d with
  | zero =>
    refine ⟨Function.update (fun m => (∅ : Set (Space m))) 0 P,fun _ => 0,
      Function.update_self _ _ _,fun m lt => ?_⟩
    omega
  | succ m ih =>
    obtain ⟨l,q,h⟩ := stage hk cv full
    obtain ⟨X,J,eq,steps⟩ := ih h.compact h.convex h.full
    refine ⟨Function.update X (m+1) P,Function.update J (m+1) l,
      Function.update_self _ _ _,fun i lt => ?_⟩
    rw [Function.update_of_ne (show i ≠ m+1 by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with g|rfl
    · rw [Function.update_of_ne (show i+1 ≠ m+1 by omega),
        Function.update_of_ne (show i+1 ≠ m+1 by omega)]
      exact steps i g
    · rw [Function.update_self,Function.update_self,eq]
      exact h

theorem Chain.length {X : ∀ m, Set (Space m)} {J : ℕ → ℝ}
    (h : Chain P X J) {m : ℕ} (lt : m+1 < d) : J (m+1) ≤ 2 * J (m+2) := by
  obtain ⟨v,hv,c⟩ := (h.2 m (by omega)).attained
  exact (h.2 (m+1) lt).base_bound v hv.1 hv.2.1 _ c

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.stage
assert_kernel_only Hollow.Diameter.Stage.shrink
assert_kernel_only Hollow.Diameter.chain
assert_kernel_only Hollow.Diameter.Chain.length
#print axioms Hollow.Diameter.stage
#print axioms Hollow.Diameter.chain
#print axioms Hollow.Diameter.Chain.length

namespace Hollow.Diameter

variable {d m : ℕ} {P : Set (Space d)} {X : ∀ m, Set (Space m)} {J : ℕ → ℝ}

/-- Every member of the chain is an actual image of the original body
by a linear map surjective on the whole integer lattice. -/
theorem Chain.projected (h : Chain P X J) (le : m ≤ d) :
    ∃ g : Space d →ₗ[ℝ] Space m, g '' P = X m ∧ g '' Lattice d = Lattice m := by
  have step (n : ℕ) (u : m ≤ n) (v : n ≤ d) :
      ∃ g : Space n →ₗ[ℝ] Space m, g '' X n = X m ∧ g '' Lattice n = Lattice m := by
    induction n,u using Nat.le_induction with
    | base => exact ⟨LinearMap.id,by simp,by simp⟩
    | succ n _ ih =>
      obtain ⟨g,hg,gg⟩ := ih (by omega)
      obtain ⟨f,hf,ff⟩ := (h.2 n v).projected
      refine ⟨g.comp f,?_,?_⟩
      · change (fun x => g (f x)) '' X (n+1) = _
        rw [← image_image,hf,hg]
      · change (fun x => g (f x)) '' Lattice (n+1) = _
        rw [← image_image,ff,gg]
  rw [← h.1]
  exact step d le le_rfl

theorem Chain.drop (h : Chain P X J) (le : m ≤ d) :
    Chord.radius (Lattice d) P ≤ Chord.radius (Lattice m) (X m) +
      ∑ i ∈ Finset.Ioc m d, 1 / J i := by
  have step (n : ℕ) (u : m ≤ n) (v : n ≤ d) :
      Chord.radius (Lattice n) (X n) ≤ Chord.radius (Lattice m) (X m) +
        ∑ i ∈ Finset.Ioc m n, 1 / J i := by
    induction n,u using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn,← add_assoc]
      exact (h.2 n v).drop.trans (add_le_add_left (ih (by omega)) _)
  rw [← h.1]
  exact step d le le_rfl

theorem Chain.shrink (h : Chain P X J) (lt : m < d)
    (hol : Disjoint (Lattice d) (interior P))
    (cv : Convex ℝ P) (full : (interior P).Nonempty) {s : ℝ} (sp : 0 < s)
    (st : s ≤ 1 - ∑ i ∈ Finset.Ioc m d, 1 / J i) : CanShrink (X m) s := by
  apply (shrink_iff sp (h.2 m lt).convex (h.2 m lt).full).mpr
  exact st.trans (sub_le_iff_le_add.mpr
    ((Chord.hollow_radius periodic full cv hol).trans (h.drop lt.le)))

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.Chain.projected
assert_kernel_only Hollow.Diameter.Chain.drop
assert_kernel_only Hollow.Diameter.Chain.shrink
#print axioms Hollow.Diameter.Chain.projected
#print axioms Hollow.Diameter.Chain.drop
#print axioms Hollow.Diameter.Chain.shrink
