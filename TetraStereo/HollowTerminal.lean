module

public import TetraStereo.HollowMarkedInterior
public import TetraStereo.HollowUniversal
public import TetraStereo.HollowTwo

@[expose] public section

/-! Terminal marked quotient. A one-dimensional central section is an
interval of length at most one. Equality fixes both integer endpoints. -/
noncomputable section
open Set MeasureTheory Filter
namespace Hollow.Marked
open Diameter

theorem one_interval {S : Set (Space 1)} (cp : IsCompact S) (cv : Convex ℝ S)
    (ne : S.Nonempty) :
    ∃ l r : ℝ, l ≤ r ∧ S = {y | y 0 ∈ Icc l r} ∧ volume.real S = r-l := by
  let g : Space 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h := cp.image g.continuous_of_finiteDimensional
  let l := sInf (g '' S)
  let r := sSup (g '' S)
  have eq : g '' S = Icc l r :=
    Subset.antisymm (fun _ m => ⟨csInf_le h.bddBelow m,le_csSup h.bddAbove m⟩)
      ((cv.linear_image g).ordConnected.out (h.sInf_mem (ne.image g)) (h.sSup_mem (ne.image g)))
  have lr : l ≤ r := csInf_le h.bddBelow (h.sSup_mem (ne.image g))
  have pre : S = e ⁻¹' Icc l r := by
    rw [← eq]
    exact (preimage_image_eq _ e.injective).symm
  have vol : volume.real S = r-l := by
    rw [pre, ← Real.volume_real_Icc_of_le lr, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv (Icc l r))
  exact ⟨l,r,lr,pre,vol⟩

theorem terminal_interval {S : Set (Space 1)} (cp : IsCompact S) (cv : Convex ℝ S)
    (ne : S.Nonempty) (hol : Disjoint (Lattice 1) (interior S)) :
    volume.real S ≤ 1 ∧ (volume.real S = 1 →
      ∃ z : ℤ, S = {y | y 0 ∈ Icc (z:ℝ) ((z:ℝ)+1)}) := by
  obtain ⟨l,r,_,eq,vol⟩ := one_interval cp cv ne
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have pre : S = e ⁻¹' Icc l r := eq
  have avoid : ∀ z : ℤ, l < z → (z:ℝ) < r → False := by
    intro z hz hr
    apply disjoint_left.mp hol (show (fun _ => (z:ℝ)) ∈ Lattice 1 from ⟨fun _ => z,rfl⟩)
    rw [pre]
    apply preimage_interior_subset_interior_preimage (show Continuous e from continuous_apply _)
    rw [interior_Icc]
    exact ⟨hz,hr⟩
  obtain ⟨bound,rigid⟩ := Two.hollow_interval avoid
  refine ⟨vol.trans_le bound,fun a => ?_⟩
  obtain ⟨z,zl,zr⟩ := rigid (vol.symm.trans a)
  exact ⟨z,by rw [pre,zl,zr]; rfl⟩

variable {k : ℕ} {K : Set (Space k × Space 1)} {a : Space k} {G : ℝ}

theorem terminal_mass (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (lat : a ∈ Lattice k) (ha : a ∈ interior (base K)) :
    mass K a ≤ 1 ∧ (mass K a = 1 →
      ∃ z : ℤ, fibre K a = {y | y 0 ∈ Icc (z:ℝ) ((z:ℝ)+1)}) := by
  have hc : Convex ℝ (fibre K a) := by
    intro x hx y hy s t hs ht st
    have p := cv (show (a,x) ∈ K from hx) (show (a,y) ∈ K from hy) hs ht st
    change (s • a+t • a,s • x+t • y) ∈ K at p
    rw [← add_smul,st,one_smul] at p
    exact p
  apply terminal_interval (compact hk a) hc ((fibre_full cv full ha).mono interior_subset)
  rw [fibre_interior cv full ha,disjoint_left]
  exact fun x hx hi => disjoint_left.mp hol (show (a,x) ∈ Lattice k ×ˢ Lattice 1 from ⟨lat,hx⟩) hi

/-- In fibre dimension one the normalized affine majorant suffices directly.
The base need not be a lattice polytope once the first moment is known. -/
theorem terminal_at (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (lat : a ∈ Lattice k) (ha : a ∈ interior (base K)) (mark : First (base K) a G) :
    ((k+1).factorial:ℝ)*volume.real K ≤ G^2 := by
  have ma := mass_positive hk cv full ha
  obtain ⟨h,e,nn,le⟩ := normal cv hk zero_lt_one ha ma
  simp only [pow_one] at le
  have length := (terminal_mass hk cv full hol lat ha).1
  exact (mul_le_mul_of_nonneg_left (le.trans (mul_le_of_le_one_left
    (setIntegral_nonneg (hk.image continuous_fst).measurableSet nn) length))
    (Nat.cast_nonneg _)).trans (mark h e nn)

theorem terminal (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (ha : (0:Space k) ∈ interior (base K)) (mark : First (base K) 0 G) :
    ((k+1).factorial:ℝ)*volume.real K ≤ G^2 :=
  terminal_at hk cv full hol ⟨0, by ext; simp⟩ ha mark

end Hollow.Marked
assert_kernel_only Hollow.Marked.one_interval
assert_kernel_only Hollow.Marked.terminal_interval
assert_kernel_only Hollow.Marked.terminal_mass
assert_kernel_only Hollow.Marked.terminal_at
assert_kernel_only Hollow.Marked.terminal
#print axioms Hollow.Marked.terminal_at
#print axioms Hollow.Marked.terminal

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {a : Space k} {G : ℝ}

/-- Equality in the integral inequality forbids even a boundary deficit.
Upper semicontinuity makes any strict deficit persist on an open set. -/
theorem terminal_saturation (hk : IsCompact K) (cv : Convex ℝ K)
    (ha : a ∈ interior (base K)) (mark : First (base K) a G)
    (big : G^2 ≤ ((k+1).factorial:ℝ)*volume.real K)
    (h : Space k →ᵃ[ℝ] ℝ) (he : h a ≤ 1) (bd : ∀ x ∈ base K, mass K x ≤ h x) :
    h a = 1 ∧ ∀ x ∈ base K, mass K x = h x := by
  let b := h + AffineMap.const ℝ (Space k) (1-h a)
  have b0 : b a = 1 := by change h a + (1-h a) = 1; ring
  have up (x) : h x ≤ b x := le_add_of_nonneg_right (sub_nonneg.mpr he)
  have ub (x) (hx : x ∈ base K) : mass K x ≤ b x := (bd x hx).trans (up x)
  have m := mark b b0 (fun x hx => le_trans (show 0 ≤ mass K x from measureReal_nonneg) (ub x hx))
  rw [fubini hk] at big
  have le := (mul_le_mul_iff_right₀ (by positivity : 0 < ((k+1).factorial:ℝ))).mp (m.trans big)
  have cp : IsCompact (base K) := hk.image continuous_fst
  have v : Convex ℝ (base K) := cv.linear_image (LinearMap.fst ℝ _ _)
  have ct := b.continuous_of_finiteDimensional
  have bi := ct.continuousOn.integrableOn_compact (μ := volume) cp
  have eq (x) (hx : x ∈ base K) : mass K x = b x := by
    apply (ub x hx).eq_of_not_lt
    intro bad
    obtain ⟨c,hc,cc⟩ := exists_between bad
    let U := mass K ⁻¹' Iio c ∩ b ⁻¹' Ioi c
    have op : IsOpen U := ((upper hk).isOpen_preimage _).inter (isOpen_Ioi.preimage ct)
    have cl : x ∈ closure (interior (base K)) := by
      rw [v.closure_interior_eq_closure_of_nonempty_interior ⟨a,ha⟩]
      exact subset_closure hx
    have pos := (op.inter isOpen_interior).measure_pos volume
      (mem_closure_iff.mp cl U op ⟨hc,cc⟩)
    have lt : 0 < ∫ y in base K, b y - mass K y := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem cp.measurableSet).mono (fun y hy => sub_nonneg.mpr (ub y hy)))
        (bi.sub (bounded_mass hk))).mpr (pos.trans_le (measure_mono ?_))
      intro y hy
      exact ⟨(sub_pos.mpr (lt_trans (show mass K y < c from hy.1.1)
        (show c < b y from hy.1.2))).ne',interior_subset hy.2⟩
    rw [integral_sub bi (bounded_mass hk)] at lt
    exact le.not_gt (sub_pos.mp lt)
  exact ⟨le_antisymm he (by rw [← b0,← eq a (interior_subset ha)]; exact bd a (interior_subset ha)),
    fun x hx => le_antisymm (bd x hx) ((up x).trans_eq (eq x hx).symm)⟩

/-- A scalar functional on the one-dimensional fibre has a global affine
support, attained at the marked base point. -/
theorem terminal_support (hk : IsCompact K) (cv : Convex ℝ K) (ha : a ∈ interior (base K))
    (l : Space 1 →ₗ[ℝ] ℝ) :
    ∃ b : Space k →ᵃ[ℝ] ℝ, (∃ y ∈ fibre K a, l y = b a) ∧
      ∀ x, ∀ y ∈ fibre K x, l y ≤ b x := by
  let F : Space k × Space 1 →ₗ[ℝ] Space k × ℝ := LinearMap.id.prodMap l
  have i : a ∈ interior (Prod.fst '' (F '' K)) := by rw [image_image]; exact ha
  obtain ⟨b,t,bd⟩ := Roof.ceiling (hk.image F.continuous_of_finiteDimensional)
    (cv.linear_image F) i
  obtain ⟨⟨x,y⟩,hy,e⟩ := t
  change (x,l y) = (a,b a) at e
  have xe : x = a := (Prod.mk.inj e).1
  subst x
  exact ⟨b,⟨y,hy,(Prod.mk.inj e).2⟩,fun x z hz => bd _ ⟨(x,z),hz,rfl⟩⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_saturation
assert_kernel_only Hollow.Marked.terminal_support
#print axioms Hollow.Marked.terminal_saturation

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {a : Space k} {G : ℝ}

/-- At equality both endpoint functions are affine on the entire base.
The integer endpoints of the central fibre differ by exactly one. -/
theorem terminal_rigid (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (lat : a ∈ Lattice k) (ha : a ∈ interior (base K)) (mark : First (base K) a G)
    (big : G^2 ≤ ((k+1).factorial:ℝ)*volume.real K) :
    ∃ l u : Space k →ᵃ[ℝ] ℝ, ∃ z : ℤ, l a = z ∧ u a = (z:ℝ)+1 ∧
      ∀ x ∈ base K, fibre K x = {y | y 0 ∈ Icc (l x) (u x)} ∧ mass K x = u x-l x := by
  let g : Space 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  obtain ⟨u,⟨b,hb,ub⟩,hi⟩ := terminal_support hk cv ha g
  obtain ⟨v,⟨c,hc,vc⟩,lo⟩ := terminal_support hk cv ha (-g)
  let l := -v
  have lb (x) (y) (hy : y ∈ fibre K x) : l x ≤ y 0 := by
    change -v x ≤ y 0
    exact neg_le.mp (lo x y hy)
  have lc : l a = c 0 := by
    change -v a = c 0
    change -(c 0) = v a at vc
    rw [← vc,neg_neg]
  change b 0 = u a at ub
  have row (x) (hx : x ∈ base K) :
      ∃ s t : ℝ, l x ≤ s ∧ t ≤ u x ∧ fibre K x = {y | y 0 ∈ Icc s t} ∧ mass K x = t-s := by
    obtain ⟨⟨w,m⟩,hm,hx⟩ := hx
    change w=x at hx
    subst w
    have cs : Convex ℝ (fibre K x) := by
      intro y hy z hz r q hr hq add
      have p := cv (show (x,y) ∈ K from hy) (show (x,z) ∈ K from hz) hr hq add
      change (r • x+q • x,r • y+q • z) ∈ K at p
      rw [← add_smul,add,one_smul] at p
      exact p
    obtain ⟨s,t,st,e,d⟩ := one_interval (compact hk x) cs ⟨m,hm⟩
    have left : (fun _ => s) ∈ fibre K x := by rw [e]; exact ⟨le_rfl,st⟩
    have right : (fun _ => t) ∈ fibre K x := by rw [e]; exact ⟨st,le_rfl⟩
    exact ⟨s,t,lb _ _ left,hi _ _ right,e,d⟩
  have atmark : mass K a = u a - l a := by
    obtain ⟨s,t,ls,tu,e,d⟩ := row a (interior_subset ha)
    rw [e] at hb hc
    have h1 : s ≤ l a := lc.symm ▸ hc.1
    have h2 : u a ≤ t := ub ▸ hb.2
    rw [d,le_antisymm h1 ls,le_antisymm tu h2]
  obtain ⟨cap,rigid⟩ := terminal_mass hk cv full hol lat ha
  obtain ⟨he,eq⟩ := terminal_saturation hk cv ha mark big (u-l) (atmark.symm.trans_le cap) (by
    intro x hx
    obtain ⟨s,t,ls,tu,_,d⟩ := row x hx
    exact d.trans_le (sub_le_sub tu ls))
  change u a-l a = 1 at he
  obtain ⟨z,ez⟩ := rigid (atmark.trans he)
  rw [ez] at hb hc
  have left : (z:ℝ) ≤ l a := lc.symm ▸ hc.1
  have right : u a ≤ (z:ℝ)+1 := ub ▸ hb.2
  refine ⟨l,u,z,by linarith,by linarith,?_⟩
  intro x hx
  obtain ⟨s,t,ls,tu,e,d⟩ := row x hx
  have len : mass K x = u x-l x := eq x hx
  exact ⟨by rw [e,show s=l x by linarith,show t=u x by linarith],len⟩

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_rigid
#print axioms Hollow.Marked.terminal_rigid

namespace Hollow.Marked
open Diameter
variable {k : ℕ} {K : Set (Space k × Space 1)} {a : Space k} {G : ℝ}

/-- At an eligible terminal projection the large-volume assumption forces
the small-base alternative, with equality in the base threshold as well. -/
theorem terminal_base (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice k ×ˢ Lattice 1) (interior K))
    (kp : 0 < k) (p : Simplex.LatticePolytope (base K))
    (lat : a ∈ Lattice k) (ha : a ∈ interior (base K))
    (eligible : (k.factorial:ℝ)*volume.real (base K) ≤ G ∨
      ∀ h : Space k →ᵃ[ℝ] ℝ, h a = 1 → (∀ x ∈ base K, 0 ≤ h x) →
        ((k+1).factorial:ℝ)*(∫ x in base K, h x) < G^2)
    (big : G^2 ≤ ((k+1).factorial:ℝ)*volume.real K) :
    (k.factorial:ℝ)*volume.real (base K) = G := by
  obtain ⟨h,e,nn,le⟩ := normal cv hk zero_lt_one ha (mass_positive hk cv full ha)
  simp only [pow_one] at le
  have length := (terminal_mass hk cv full hol lat ha).1
  have upper := big.trans (mul_le_mul_of_nonneg_left (le.trans
    (mul_le_of_le_one_left (setIntegral_nonneg (hk.image continuous_fst).measurableSet nn) length))
    (Nat.cast_nonneg _))
  have low := upper.trans (universal_at kp p lat ha h e nn)
  have nn' : 0 ≤ (k.factorial:ℝ)*volume.real (base K) :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  exact le_antisymm (eligible.resolve_right (fun s => (s h e nn).not_ge upper))
    (by nlinarith only [low,nn'])

end Hollow.Marked
assert_kernel_only Hollow.Marked.terminal_base
#print axioms Hollow.Marked.terminal_base
