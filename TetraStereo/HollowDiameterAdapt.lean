module

public import TetraStereo.HollowDiameterPeak

@[expose] public section

/-! A primitive direction can be made any chosen coordinate axis by a
lattice automorphism. Use the least positive entry over all changes of
coordinates, then shear all the remaining entries at once. -/
open Set
noncomputable section
namespace Hollow.Diameter

variable {d : ℕ} {v : Space d}
abbrev Auto (d : ℕ) := Space d ≃ₗ[ℝ] Space d

def Integral (e : Auto d) : Prop := ∀ x, e x ∈ Lattice d ↔ x ∈ Lattice d

theorem Integral.trans {e f : Auto d} (he : Integral e) (hf : Integral f) :
    Integral (e.trans f) := fun x => (hf _).trans (he x)

theorem integral_of_maps (e : Auto d) (f : MapsTo e (Lattice d) (Lattice d))
    (g : MapsTo e.symm (Lattice d) (Lattice d)) : Integral e := by
  refine fun x => ⟨fun hx => ?_,fun hx => f hx⟩
  simpa only [LinearEquiv.symm_apply_apply] using g hx

def swap (i j : Fin d) : Auto d where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := rfl
  map_smul' r x := rfl

theorem swap_integral (i j : Fin d) : Integral (swap i j) := by
  apply integral_of_maps
  all_goals
    rintro _ ⟨z,rfl⟩
    exact ⟨fun k => z (Equiv.swap i j k),rfl⟩

theorem neg_integral : Integral (LinearEquiv.neg ℝ : Auto d) := by
  apply integral_of_maps
  all_goals
    rintro _ ⟨z,rfl⟩
    exact ⟨-z,by ext; simp⟩

def shear (i : Fin d) (w : Fin d → ℤ) (h : w i = 0) : Auto d where
  toFun x j := x j - w j * x i
  invFun x j := x j + w j * x i
  left_inv x := by ext; simp [h]
  right_inv x := by ext; simp [h]
  map_add' x y := by ext; simp; ring
  map_smul' r x := by ext; simp; ring

theorem shear_integral (i : Fin d) (w : Fin d → ℤ) (h : w i = 0) :
    Integral (shear i w h) := by
  apply integral_of_maps
  · rintro _ ⟨z,rfl⟩
    exact ⟨fun j => z j - w j * z i,by ext; simp [shear]⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨fun j => z j + w j * z i,by ext; simp [shear]⟩

theorem positive_entry (hv : Primitive v) (i : Fin d) :
    ∃ e : Auto d, Integral e ∧ 0 < e v i := by
  have h : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv.2.1 (funext h)
  obtain ⟨j,hj⟩ := h
  rcases lt_or_gt_of_ne hj with h|h
  · refine ⟨(swap i j).trans (LinearEquiv.neg ℝ),
      (swap_integral i j).trans neg_integral,?_⟩
    simpa [swap]
  · exact ⟨swap i j,swap_integral i j,by simpa [swap]⟩

theorem pivot (hv : Primitive v) (i : Fin d) :
    ∃ e : Auto d, Integral e ∧ 0 < e v i ∧
      ∀ f : Auto d, Integral f → ∀ j, 0 < f v j → e v i ≤ f v j := by
  classical
  let S := fun m : ℕ => 0 < m ∧ ∃ e : Auto d, Integral e ∧ e v i = m
  have pos : ∀ f : Auto d, Integral f → ∀ j, 0 < f v j → ∃ m, S m ∧ f v j = m := by
    intro f hf j hj
    obtain ⟨z,eq⟩ := (hf v).mpr hv.1
    have g : (z j : ℝ) = f v j := congrFun eq j
    have jp : 0 < z j := by rw [← g] at hj; exact_mod_cast hj
    have en : f v j = (z j).toNat := by rw [← g,← Int.cast_natCast,Int.toNat_of_nonneg jp.le]
    refine ⟨(z j).toNat,⟨by omega,f.trans (swap i j),hf.trans (swap_integral i j),?_⟩,en⟩
    simpa [swap]
  have hs : ∃ m, S m := by
    obtain ⟨f,hf,p⟩ := positive_entry hv i
    obtain ⟨m,a,_⟩ := pos f hf i p
    exact ⟨m,a⟩
  obtain ⟨hp,e,he,eq⟩ := Nat.find_spec hs
  refine ⟨e,he,by rw [eq]; exact_mod_cast hp,fun f hf j hj => ?_⟩
  obtain ⟨m,a,b⟩ := pos f hf j hj
  rw [eq,b]
  exact_mod_cast Nat.find_min' hs a

theorem adapt (hv : Primitive v) (i : Fin d) :
    ∃ e : Auto d, Integral e ∧ e v = Pi.single i 1 := by
  obtain ⟨f,hf,hp,minimal⟩ := pivot hv i
  let w := fun j => if j = i then (0:ℤ) else ⌊f v j / f v i⌋
  have wi : w i = 0 := ite_eq_left rfl
  let e := f.trans (shear i w wi)
  have he : Integral e := hf.trans (shear_integral i w wi)
  have axis : e v = f v i • (Pi.single i 1 : Space d) := by
    ext j
    by_cases h : j = i
    · subst j; simp [e,shear,wi]
    simp only [Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
    have ez : e v j = f v j - ⌊f v j / f v i⌋ * f v i := by
      simp [e,shear,w,h]
    have nz : 0 ≤ e v j := by
      rw [ez]
      exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))
    by_contra ne
    have b := minimal e he j (lt_of_le_of_ne nz (Ne.symm ne))
    rw [ez] at b
    linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (f v j / f v i))]
  have one : (Pi.single i 1 : Space d) ∈ Lattice d := by
    refine ⟨Pi.single i 1,?_⟩
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  have inv : (f v i)⁻¹ • v ∈ Lattice d := by
    rw [← he,map_smul,axis,inv_smul_smul₀ hp.ne']
    exact one
  obtain ⟨m,hm⟩ := hv.2.2 _ inv
  have mp : 0 < m := by
    have h := inv_pos.mpr hp
    rw [hm] at h
    exact_mod_cast h
  have ub : f v i ≤ 1 := by
    apply (one_le_inv₀ hp).mp
    rw [hm]
    exact_mod_cast (show (1:ℤ) ≤ m by omega)
  obtain ⟨z,hz⟩ := (hf v).mpr hv.1
  have g : (z i:ℝ) = f v i := congrFun hz i
  have zp : 0 < z i := by rw [← g] at hp; exact_mod_cast hp
  have lb : 1 ≤ f v i := by rw [← g]; exact_mod_cast (show (1:ℤ) ≤ z i by omega)
  exact ⟨e,he,by rw [axis,le_antisymm ub lb,one_smul]⟩

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.pivot
assert_kernel_only Hollow.Diameter.adapt
#print axioms Hollow.Diameter.adapt

open MeasureTheory
open scoped Pointwise
namespace Hollow.Diameter
variable {d : ℕ} {e : Auto d} {K : Set (Space d)} {L : ℝ}

theorem Integral.symm (he : Integral e) : Integral e.symm := by
  intro x
  rw [← he (e.symm x),LinearEquiv.apply_symm_apply]

theorem Integral.det_int (he : Integral e) :
    ∃ m : ℤ, LinearMap.det e.toLinearMap = m := by
  have h (j : Fin d) : ∃ v : Fin d → ℤ, (fun i => (v i : ℝ)) = e (Pi.single j 1) := by
    apply (he _).mpr
    refine ⟨Pi.single j 1,?_⟩
    ext i
    by_cases a : i = j
    · subst i; simp
    · simp [a]
  choose w hw using h
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => w j i
  have mat : M.map (fun t => (t : ℝ)) = LinearMap.toMatrix' e.toLinearMap := by
    ext i j
    exact congrFun (hw j) i
  refine ⟨M.det,?_⟩
  rw [← LinearMap.det_toMatrix',← mat,← Int.cast_det]

theorem Integral.det_unit (he : Integral e) : |LinearMap.det e.toLinearMap| = 1 := by
  have det : LinearMap.det e.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp,show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by
      ext x; simp,LinearMap.det_id]
  obtain ⟨m,a⟩ := he.det_int
  obtain ⟨n,b⟩ := he.symm.det_int
  rw [a,b] at det
  have h : m * n = 1 := by exact_mod_cast det
  have u := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one n h)
  rw [a]
  rcases u with u|u <;> simp [u]

theorem Integral.mass (he : Integral e) (K : Set (Space d)) :
    volume (e '' K) = volume K := by
  change volume (e.toLinearMap '' K) = _
  rw [volume.addHaar_image_linearMap, he.det_unit]
  simp

theorem Integral.bound (he : Integral e) (b : Bound K L) : Bound (e '' K) L := by
  rintro v hv nz r ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,eq⟩
  refine b (e.symm v) ((he.symm v).mpr hv) (by simpa) r ⟨x,hx,y,hy,?_⟩
  apply e.injective
  rwa [map_sub,map_smul,LinearEquiv.apply_symm_apply]

theorem Integral.radius (he : Integral e) (K : Set (Space d)) :
    Chord.radius (Lattice d) (e '' K) = Chord.radius (Lattice d) K := by
  unfold Chord.radius
  congr 1
  ext s
  refine ⟨fun h => ⟨h.1,fun z => ?_⟩,fun h => ⟨h.1,fun z => ?_⟩⟩
  · obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := h.2 (e z)
    exact ⟨x,hx,(he _).mp (by rwa [map_add,map_smul])⟩
  · obtain ⟨x,hx,mem⟩ := h.2 (e.symm z)
    have m := (he _).mpr mem
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply] at m
    exact ⟨_,⟨x,hx,rfl⟩,m⟩

theorem coordinate_peak (hk : IsCompact K) (full : (interior K).Nonempty) (i : Fin d) :
    ∃ e : Auto d, Integral e ∧ ∃ L > (0:ℝ), Bound (e '' K) L ∧
      L • (Pi.single i 1 : Space d) ∈ (e '' K) - (e '' K) := by
  obtain ⟨l,hl,b,v,hv,⟨x,hx,y,hy,eq⟩⟩ := peak (Nat.zero_lt_of_lt i.isLt) hk full
  obtain ⟨e,he,ev⟩ := adapt hv i
  refine ⟨e,he,l,hl,he.bound b,e x,mem_image_of_mem _ hx,e y,mem_image_of_mem _ hy,?_⟩
  change x-y = l • v at eq
  change e x - e y = _
  rw [← map_sub,eq,map_smul,ev]

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.Integral.det_unit
assert_kernel_only Hollow.Diameter.Integral.mass
assert_kernel_only Hollow.Diameter.Integral.radius
assert_kernel_only Hollow.Diameter.coordinate_peak
#print axioms Hollow.Diameter.Integral.mass
#print axioms Hollow.Diameter.coordinate_peak

assert_kernel_only Hollow.Diameter.Integral.bound
assert_kernel_only Hollow.Diameter.Integral.det_int
assert_kernel_only Hollow.Diameter.Integral.symm
assert_kernel_only Hollow.Diameter.Integral.trans
assert_kernel_only Hollow.Diameter.positive_entry
assert_kernel_only Hollow.Diameter.swap_integral
assert_kernel_only Hollow.Diameter.shear_integral
assert_kernel_only Hollow.Diameter.neg_integral
assert_kernel_only Hollow.Diameter.integral_of_maps
assert_kernel_only Hollow.Diameter.final_scale
assert_kernel_only Hollow.Diameter.small_grid
assert_kernel_only Hollow.Diameter.mem_grid
assert_kernel_only Hollow.Diameter.integral
assert_kernel_only Hollow.Diameter.zero_miss
