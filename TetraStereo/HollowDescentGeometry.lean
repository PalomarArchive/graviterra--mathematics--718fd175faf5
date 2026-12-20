module

public import TetraStereo.HollowDescentWide
public import TetraStereo.HollowDiameter
public import TetraStereo.HollowFubiniCone
public import TetraStereo.HollowChordCover

@[expose] public section

/-!
# From adapted lattice coordinates to the projection inequalities

A single transfer uses an actual translate with lattice-free interior,
without taking a supremum or assuming a covering scale is attained.
The diameter, cylinder and length inequalities are derived from their
geometric counterparts. The chart must identify the lattice with the
split product grid, preserve volume and realize a longest chord vertically.
-/

open Set MeasureTheory
open scoped Pointwise

namespace Hollow.Integral.Descent
open Diameter

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ S : Set E} {s t : ℝ}

/-- A translate of the scaled interior misses the entire lattice. -/
def Available (Λ S : Set E) (s : ℝ) : Prop :=
  ∃ z : E, ∀ x ∈ interior S, z+s • x ∉ Λ

theorem Available.unit (h : Disjoint Λ (interior S)) : Available Λ S 1 := by
  refine ⟨0,fun x hx => ?_⟩
  rw [one_smul,zero_add]
  exact fun hlat => disjoint_left.mp h hlat hx

theorem Available.shrink (h : Available Λ S t) (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (sp : 0 < s) (le : s ≤ t) :
    Available Λ S s := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨x,hx⟩ := full
  have tp := sp.trans_le le
  refine ⟨z+(t-s) • x,fun y hy => ?_⟩
  have q := cv.interior hx hy (div_nonneg (sub_nonneg.mpr le) tp.le)
    (div_nonneg sp.le tp.le) (by rw [← add_div,sub_add_cancel,div_self tp.ne'])
  have m := hz _ q
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ tp.ne',
    mul_div_cancel₀ _ tp.ne',← add_assoc] at m
  exact m

theorem Available.move (h : Available Λ S t) (e : E ≃L[ℝ] F) :
    Available (e '' Λ) (e '' S) t := by
  obtain ⟨z,hz⟩ := h
  refine ⟨e z,fun y hy => ?_⟩
  have eq : e '' interior S = interior (e '' S) := e.toHomeomorph.image_interior _
  rw [← eq] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [← map_smul,← map_add]
  exact fun he => hz x hx ((e.injective.mem_set_image).mp he)

theorem Available.project {K : Set (E × ℝ)} {L : ℝ} {x : E}
    (h : Available (Chord.grid Λ) K t) (cv : Convex ℝ K)
    (full : (interior K).Nonempty) (ch : x ∈ Chord.level K L)
    (lp : 0 < L) (sp : 0 < s) (le : s ≤ t-1/L) :
    Available Λ (Prod.fst '' K) s := by
  obtain ⟨z,hz⟩ := h.shrink cv full (add_pos sp (one_div_pos.mpr lp))
    (le_sub_iff_add_le.mp le)
  by_contra bad
  unfold Available at bad
  push Not at bad
  have multi : Chord.multiple Λ (interior (Prod.fst '' K)) Unit s := by
    intro w
    obtain ⟨y,hy,hg⟩ := bad w
    exact ⟨fun _ => w+s • y,fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨hg,_,⟨y,hy,rfl⟩,rfl⟩⟩
  have lift := Chord.multiple_lift cv full ch lp sp multi 1
  rw [Nat.cast_one] at lift
  obtain ⟨_,_,hg⟩ := lift z
  obtain ⟨grid,_,⟨a,ha,rfl⟩,eq⟩ := hg ((),0)
  rw [← eq] at grid
  exact hz a ha grid

end Transfer

/-- One choice of lattice coordinates. The volume equality is for the
single body, so global measure preservation is unnecessary here. -/
structure Chart {i n : ℕ} (K : Set (Space i)) (Q : Set (Space n)) (L : ℝ) where
  e : Space i ≃L[ℝ] Space n × ℝ
  grid : e '' Lattice i = Chord.grid (Lattice n)
  base : Prod.fst '' (e '' K) = Q
  mass : volume.real (e '' K) = volume.real K
  vertical : (Chord.level (e '' K) L).Nonempty

namespace Chart

variable {i n : ℕ} {K : Set (Space i)} {Q : Set (Space n)} {L : ℝ}
    (c : Chart K Q L)
include c

theorem bound (h : Bound K L) (v : Space n × ℝ) (hv : v ∈ Chord.grid (Lattice n))
    (nz : v ≠ 0) (s : ℝ) (hs : s • v ∈ (c.e '' K) - (c.e '' K)) : s ≤ L := by
  rw [← c.grid] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  have wn : w ≠ 0 := by rintro rfl; exact nz (map_zero _)
  apply h w hw wn s
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,eq⟩ := hs
  exact ⟨a,ha,b,hb,c.e.injective (by rw [map_sub,map_smul]; exact eq)⟩

theorem vertical_max (h : Bound K L) (s : ℝ) (hs : (Chord.level (c.e '' K) s).Nonempty) :
    s ≤ L := by
  obtain ⟨x,w,hw,hw'⟩ := hs
  apply c.bound h (0,1) ⟨⟨0,by ext; simp⟩,1,by simp⟩ (by simp)
  exact ⟨_,hw',_,hw,Prod.ext (by simp) (by simp)⟩

theorem cylinder (h : Bound K L) (cv : Convex ℝ K) (hk : IsCompact K) (lp : 0 < L) :
    volume.real K ≤ L * volume.real Q := by
  have z := Chord.cylinder_bound (cv.linear_image c.e.toLinearEquiv.toLinearMap)
    (hk.image c.e.continuous) lp.le (c.vertical_max h)
  change volume.real (c.e '' K) ≤ volume.real (Prod.fst '' (c.e '' K)) * L at z
  rw [c.mass,c.base,mul_comm] at z
  exact z

theorem length (h : Bound K L) (cv : Convex ℝ K) (lp : 0 < L)
    {v : Space n} (hv : v ∈ Lattice n) (nz : v ≠ 0)
    {s : ℝ} (hs : s • v ∈ Q - Q) : s ≤ 2*L := by
  have bd : Chord.liftBound (c.e '' K) v L := by
    intro k r
    exact c.bound h (v,k) ⟨hv,k,rfl⟩ (fun e => nz (congrArg Prod.fst e)) r
  obtain ⟨a,ha,b,hb,eq⟩ := hs
  rw [← c.base,← Chord.level_zero] at ha hb
  have e : b+s • v = a := by rw [← eq,add_sub_cancel]
  obtain ⟨x,hx⟩ := c.vertical
  have z := Chord.diameter (cv.linear_image c.e.toLinearEquiv.toLinearMap) lp hx bd hb
    (show b+s • v ∈ Chord.level (c.e '' K) 0 by rw [e]; exact ha)
  exact z.trans (max_le (by linarith) (by linarith))

theorem contract (cv : Convex ℝ K) (full : (interior K).Nonempty) (lp : 0 < L)
    {s t : ℝ} (h : Available (Lattice i) K t) (sp : 0 < s) (le : s ≤ t-1/L) :
    Available (Lattice n) Q s := by
  have eq : c.e '' interior K = interior (c.e '' K) := c.e.toHomeomorph.image_interior _
  have hi := full.image c.e
  rw [eq] at hi
  have h' := h.move c.e
  rw [c.grid] at h'
  rw [← c.base]
  obtain ⟨x,hx⟩ := c.vertical
  exact h'.project (cv.linear_image c.e.toLinearEquiv.toLinearMap) hi hx lp sp le

end Chart
end Hollow.Integral.Descent
assert_kernel_only Hollow.Integral.Descent.Available.unit
#print axioms Hollow.Integral.Descent.Available.unit
assert_kernel_only Hollow.Integral.Descent.Available.shrink
#print axioms Hollow.Integral.Descent.Available.shrink
assert_kernel_only Hollow.Integral.Descent.Available.move
#print axioms Hollow.Integral.Descent.Available.move
assert_kernel_only Hollow.Integral.Descent.Available.project
#print axioms Hollow.Integral.Descent.Available.project
assert_kernel_only Hollow.Integral.Descent.Chart.bound
#print axioms Hollow.Integral.Descent.Chart.bound
assert_kernel_only Hollow.Integral.Descent.Chart.vertical_max
#print axioms Hollow.Integral.Descent.Chart.vertical_max
assert_kernel_only Hollow.Integral.Descent.Chart.cylinder
#print axioms Hollow.Integral.Descent.Chart.cylinder
assert_kernel_only Hollow.Integral.Descent.Chart.length
#print axioms Hollow.Integral.Descent.Chart.length
assert_kernel_only Hollow.Integral.Descent.Chart.contract
#print axioms Hollow.Integral.Descent.Chart.contract

namespace Hollow.Integral.Descent
open Diameter

/-- Data for a family of full-dimensional bodies in adapted coordinates.
Here the rank-three chord need not be the kernel of a further projection. -/
structure Charts (d : ℕ) (K : ∀ i, Set (Space i)) (J : ℕ → ℝ) : Prop where
  hollow : Disjoint (Lattice d) (interior (K d))
  pos : ∀ i, 4 ≤ i → i ≤ d → 0 < J i
  compact : ∀ i, 4 ≤ i → i ≤ d → IsCompact (K i)
  convex : ∀ i, 4 ≤ i → i ≤ d → Convex ℝ (K i)
  full : ∀ i, 4 ≤ i → i ≤ d → (interior (K i)).Nonempty
  bound : ∀ i, 4 ≤ i → i ≤ d → Bound (K i) (J i)
  split : ∀ i, 4 ≤ i → i ≤ d → Nonempty (Chart (K i) (K (i-1)) (J i))
  chord : ∀ i, 3 ≤ i → i < d → ∃ v ∈ Lattice i, v ≠ 0 ∧ J i • v ∈ K i - K i

theorem Charts.projections {d : ℕ} {K : ∀ i, Set (Space i)} {J : ℕ → ℝ}
    (g : Charts d K J) :
    Projections d (fun i => volume.real (K i)) J (fun i => Available (Lattice i) (K i)) := by
  refine ⟨Available.unit g.hollow,g.pos,?_,?_,?_,?_⟩
  · intro i hi li
    exact Diameter.volume_bound (g.convex i hi li) (g.full i hi li)
      (g.bound i hi li) (g.pos i hi li)
  · intro i hi li
    obtain ⟨c⟩ := g.split i hi li
    exact c.cylinder (g.bound i hi li) (g.convex i hi li) (g.compact i hi li) (g.pos i hi li)
  · intro i hi li
    obtain ⟨c⟩ := g.split i hi li
    obtain ⟨v,hv,nz,hs⟩ := g.chord (i-1) (by omega) (by omega)
    exact c.length (g.bound i hi li) (g.convex i hi li) (g.pos i hi li) hv nz hs
  intro i hi li t ht s sp le
  obtain ⟨c⟩ := g.split i hi li
  exact c.contract (g.convex i hi li) (g.full i hi li) (g.pos i hi li) ht sp le

/-- The high-rank contradiction for actual bodies in adapted coordinates.
The two low-dimensional hypotheses concern supporting lines and planar
sections of the two indicated images. -/
theorem Charts.obstruction {d : ℕ} {K : ∀ i, Set (Space i)} {J : ℕ → ℝ}
    (g : Charts d K J) (hd : 5 ≤ d)
    (large : Large d (fun i => volume.real (K i)))
    (y : 75 < volume.real (K 4)) (b : 43/6 ≤ volume.real (K 3))
    (three : ∀ s : ℝ, 3/5 < s → s ≤ 1 → Available (Lattice 3) (K 3) s →
      Clipped.Levels (s^3*volume.real (K 3)) s (s*J 3))
    (four : Available (Lattice 4) (K 4) (99/100) →
      Clipped.Levels4 (volume.real (K 4)) (J 4) (99/100)) : False := by
  apply g.projections.impossible large hd y b
  · exact fun s sl su hs => three_of_levels (three s sl su hs) sl su
  intro hh
  exact Clipped.four ((four hh).at_scale.final (g.pos 4 le_rfl (by omega)) le_rfl)

end Hollow.Integral.Descent

assert_kernel_only Hollow.Integral.Descent.Charts.projections
#print axioms Hollow.Integral.Descent.Charts.projections
assert_kernel_only Hollow.Integral.Descent.Charts.obstruction
#print axioms Hollow.Integral.Descent.Charts.obstruction
