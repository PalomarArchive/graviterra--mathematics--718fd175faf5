module

public import TetraStereo.HollowSlices
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-! Addition of compact sets via one-dimensional superlevel sets.
The one-dimensional estimate uses two translates meeting in at most
a point. No convexity or continuity of a section profile is needed. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Slicing

theorem add_line {A B C : Set ℝ} (ha : IsCompact A) (hb : IsCompact B)
    (hc : IsCompact C) (an : A.Nonempty) (bn : B.Nonempty)
    (add : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) :
    volume.real A + volume.real B ≤ volume.real C := by
  obtain ⟨l,la,top⟩ := ha.exists_isMaxOn an continuous_id.continuousOn
  obtain ⟨r,rb,bot⟩ := hb.exists_isMinOn bn continuous_id.continuousOn
  let X := (fun x => x+r) '' A
  let Y := (fun y => l+y) '' B
  have xk : IsCompact X := ha.image (continuous_id.add continuous_const)
  have yk : IsCompact Y := hb.image (continuous_const.add continuous_id)
  have dis : AEDisjoint volume X Y := by
    apply measure_mono_null (t := {l+r}) _ (measure_singleton _)
    rintro z ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact le_antisymm (ex ▸ add_le_add_left (show x ≤ l from top hx) r)
      (ey ▸ add_le_add_right (show r ≤ y from bot hy) l)
  have sub : X ∪ Y ⊆ C := by
    rintro z (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
    · exact add _ hx _ rb
    · exact add _ la _ hy
  have bound := measureReal_mono (μ := volume) sub hc.measure_lt_top.ne
  rw [measureReal_union₀ yk.measurableSet.nullMeasurableSet dis
    xk.measure_lt_top.ne yk.measure_lt_top.ne] at bound
  simpa only [X,Y,measureReal_def,image_add_left,image_add_right,
    measure_preimage_add,measure_preimage_add_right] using bound

theorem power_mix {a b r s : ℝ} (ar : 0 ≤ a) (br : 0 ≤ b) (rp : 0 < r) (sp : 0 < s)
    (n : ℕ) :
    (a+b)^(n+1) / (r+s)^n ≤ a^(n+1)/r^n + b^(n+1)/s^n := by
  have dp := add_pos rp sp
  have h := (convexOn_pow (𝕜 := ℝ) (n+1)).2
    (show a/r ∈ Ici (0:ℝ) from div_nonneg ar rp.le)
    (show b/s ∈ Ici (0:ℝ) from div_nonneg br sp.le)
    (div_nonneg rp.le dp.le) (div_nonneg sp.le dp.le)
    (show r/(r+s)+s/(r+s) = 1 by rw [← add_div,div_self dp.ne'])
  simp only [smul_eq_mul] at h
  rw [show r/(r+s)*(a/r)+s/(r+s)*(b/s) = (a+b)/(r+s) by field_simp,
    div_pow,div_pow,div_pow,pow_succ (r+s),pow_succ r,pow_succ s] at h
  field_simp at h ⊢
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {K : Set (ℝ × E)}

def SumBound (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] (n : ℕ) : Prop :=
  ∀ {A B C : Set E}, IsCompact A → IsCompact B → IsCompact C →
    A.Nonempty → B.Nonempty → (∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a^n ≤ volume.real A → b^n ≤ volume.real B →
    (a+b)^n ≤ volume.real C

def Peak (K : Set (ℝ × E)) (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ (∃ x ∈ base K, r^n ≤ mass K x) ∧ ∀ x ∈ base K, mass K x ≤ r^n

theorem peak_exists {n : ℕ} (hk : IsCompact K) (hn : K.Nonempty) (hv : 0 < volume.real K)
    (unit : n = 0 → ∀ x ∈ base K, mass K x = 1) : ∃ r : ℝ, Peak K n r := by
  obtain ⟨x,hx,bd⟩ := maximum hk hn
  by_cases nz : n = 0
  · exact ⟨1,zero_lt_one,⟨x,hx,by rw [unit nz x hx,one_pow]⟩,
      fun y hy => by rw [unit nz y hy,one_pow]⟩
  have pos := max_pos hk hv bd
  have eq := Real.rpow_inv_natCast_pow pos.le nz
  exact ⟨_,Real.rpow_pos_of_pos pos _,⟨x,hx,eq.le⟩,fun y hy => (bd y hy).trans eq.ge⟩

theorem sum_bands {A B C : Set (ℝ × E)} {n : ℕ}
    (ih : SumBound E n) (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (add : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) {r s : ℝ}
    (pa : Peak A n r) (pb : Peak B n s)
    (unit : n = 0 → ∀ x ∈ base C, mass C x = 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    volume.real (band A (r^n*t)) + volume.real (band B (s^n*t)) ≤
    volume.real (band C ((r+s)^n*t)) := by
  obtain ⟨rp,⟨u,hu,bu⟩,_⟩ := pa
  obtain ⟨sp,⟨v,hv,bv⟩,_⟩ := pb
  apply add_line (compact_band ha _) (compact_band hb _) (compact_band hc _)
    ⟨u,hu,(mul_le_of_le_one_right (pow_nonneg rp.le n) ht.2).trans bu⟩
    ⟨v,hv,(mul_le_of_le_one_right (pow_nonneg sp.le n) ht.2).trans bv⟩
  rintro x ⟨⟨⟨x,a⟩,hxa,rfl⟩,ax⟩ y ⟨⟨⟨y,b⟩,hyb,rfl⟩,by'⟩
  have z : x+y ∈ base C := ⟨_,add _ hxa _ hyb,rfl⟩
  refine ⟨z,?_⟩
  by_cases nz : n = 0
  · rw [unit nz _ z,nz,pow_zero,one_mul]
    exact ht.2
  let q := t ^ (n:ℝ)⁻¹
  have qt : q^n = t := Real.rpow_inv_natCast_pow ht.1.le nz
  have qp : 0 < q := Real.rpow_pos_of_pos ht.1 _
  rw [← qt,← mul_pow,add_mul]
  exact ih (compact ha x) (compact hb y) (compact hc (x+y)) ⟨a,hxa⟩ ⟨b,hyb⟩
    (fun p hp w hw => add (x,p) hp (y,w) hw) (mul_pos rp qp).le (mul_pos sp qp).le
    (by rw [mul_pow,qt];exact ax) (by rw [mul_pow,qt];exact by')

theorem product_step {n : ℕ} (ih : SumBound E n)
    (unit : n = 0 → ∀ S : Set (ℝ × E), ∀ x ∈ base S, mass S x = 1) :
    SumBound (ℝ × E) (n+1) := by
  intro A B C ha hb hc an bn add a b ap bp av bv
  rcases ap.eq_or_lt with az|ap
  · obtain ⟨x,hx⟩ := an
    have sub : (fun y => x+y) '' B ⊆ C := by
      rintro _ ⟨y,hy,rfl⟩
      exact add _ hx _ hy
    have m := measureReal_mono (μ := volume) sub hc.measure_lt_top.ne
    rw [measureReal_def,Measure.volume_eq_prod,image_add_left,measure_preimage_add] at m
    rw [← az,zero_add]
    exact bv.trans m
  rcases bp.eq_or_lt with bz|bp
  · obtain ⟨y,hy⟩ := bn
    have sub : (fun x => x+y) '' A ⊆ C := by
      rintro _ ⟨x,hx,rfl⟩
      exact add _ hx _ hy
    have m := measureReal_mono (μ := volume) sub hc.measure_lt_top.ne
    rw [measureReal_def,Measure.volume_eq_prod,image_add_right,measure_preimage_add_right] at m
    rw [← bz,add_zero]
    exact av.trans m
  obtain ⟨r,pa⟩ := peak_exists (n := n) ha an ((pow_pos ap _).trans_le av)
    (fun e => unit e A)
  obtain ⟨s,pb⟩ := peak_exists (n := n) hb bn ((pow_pos bp _).trans_le bv)
    (fun e => unit e B)
  have rp := pow_pos pa.1 n
  have sp := pow_pos pb.1 n
  have dp := pow_pos (add_pos pa.1 pb.1) n
  have ia := (bands ha rp).1
  have ib := (bands hb sp).1
  have ic := (bands hc dp).1
  have cmp := integral_mono_ae (ia.add ib) ic
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht =>
      sum_bands ih ha hb hc add pa pb (fun e => unit e C) ht)
  simp only [Pi.add_apply] at cmp
  rw [integral_add ia ib,band_eq ha rp pa.2.2,band_eq hb sp pb.2.2] at cmp
  apply (div_le_div_iff_of_pos_right dp).mp
  exact (power_mix ap.le bp.le pa.1 pb.1 n).trans
    ((add_le_add (div_le_div_of_nonneg_right av rp.le)
      (div_le_div_of_nonneg_right bv sp.le)).trans (cmp.trans (band_le hc dp)))

end Hollow.Slicing
assert_kernel_only Hollow.Slicing.add_line
assert_kernel_only Hollow.Slicing.power_mix
assert_kernel_only Hollow.Slicing.sum_bands
assert_kernel_only Hollow.Slicing.product_step
#print axioms Hollow.Slicing.product_step
