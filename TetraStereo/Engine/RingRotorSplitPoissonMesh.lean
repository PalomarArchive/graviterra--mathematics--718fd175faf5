module

public import TetraStereo.Engine.RingRotorSplitPoissonPath

@[expose] public section

/-!
# Independent Poisson counts on arbitrary log-range meshes

A mesh consists of successive range ratios t in (0,1] and arbitrary
sets of accepted counts. A block with ratio t has log-length log(1/t).
The initial range need not be the top of the restart process.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Function
namespace TetraStereo.Engine.RingSaddle.Clock
namespace Turns

abbrev Mesh := List (ℝ × Set ℕ)
def allowed (l : Mesh) := ∀ p ∈ l, 0 < p.1 ∧ p.1 ≤ 1

def check (C : ℝ) : ℝ → Mesh → Set Path
  | _, [] => univ
  | b, (t,B)::l => {x | count C (b*t) x - count C b x ∈ B} ∩ check C (b*t) l

theorem check_meas (C b : ℝ) (l : Mesh) : MeasurableSet (check C b l) := by
  induction l generalizing b with
  | nil => exact MeasurableSet.univ
  | cons p l ih =>
    rcases p with ⟨t,B⟩
    have hm : Measurable (fun x => count C (b*t) x - count C b x) :=
      (measurable_of_countable (fun p : ℕ × ℕ => p.1-p.2)).comp
        ((count_meas C (b*t)).prodMk (count_meas C b))
    exact ((show MeasurableSet B from .of_discrete).preimage hm).inter (ih _)

variable {x : Path} {C b u t : ℝ} {l : Mesh}

theorem check_scale (h : Valid C x) (hc : 0 < C) (hb : 0 < b)
    (hu : 0 < u) (hu' : u ≤ 1) (hl : allowed l) :
    x ∈ check C (b*u) l ↔ renewal C b x ∈ check C u l := by
  induction l generalizing u with
  | nil => simp [check]
  | cons p l ih =>
    rcases p with ⟨t,B⟩
    obtain ⟨ht,ht'⟩ : 0 < t ∧ t ≤ 1 := hl _ (List.mem_cons_self)
    have hv := mul_pos hu ht
    have hv' := (mul_le_of_le_one_left ht.le hu').trans ht'
    simp only [check,mem_inter_iff,mem_ofPred_eq,mul_assoc,h.count_mul hc hb hv hv',
      h.count_mul hc hb hu hu',Nat.add_sub_add_left]
    exact and_congr_right fun _ => ih hv hv' (fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem check_restart (h : Valid C x) (hc : 0 < C) (hb : 0 < b) (hl : allowed l) :
    x ∈ check C b l ↔ renewal C b x ∈ check C 1 l := by
  simpa using check_scale h hc hb one_pos le_rfl hl

end Turns
open Turns
namespace Restart
variable {Ω : Type*} {G : MeasurableSpace Ω} [MeasurableSpace Ω]
  {μ : Measure Ω} {r : Ω → Turns.Path} {C b t : ℝ} [IsProbabilityMeasure μ]

/-- Factor a test of the count from an arbitrary event of the remaining path. -/
theorem independent (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (B : Set ℕ) {U : Set Turns.Path} (hU : MeasurableSet U) :
    μ.real {ω | count C t (r ω) ∈ B ∧ renewal C t (r ω) ∈ U} =
      μ.real {ω | count C t (r ω) ∈ B} * μ.real (r ⁻¹' U) := by
  let E := fun n : B => {ω | count C t (r ω) = n.val}
  let V := {ω | renewal C t (r ω) ∈ U}
  have hm (i : B) : MeasurableSet (E i) :=
    ((count_meas C t).comp h.orig) (measurableSet_singleton _)
  have hv : MeasurableSet V := hU.preimage ((renewal_meas C t).comp h.orig)
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have he : {ω | count C t (r ω) ∈ B} = ⋃ n : B, E n := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,E]
    exact ⟨fun hω => ⟨⟨_,hω⟩,rfl⟩,by rintro ⟨i,he⟩; rw [he]; exact i.property⟩
  have hf (i : B) : μ (E i ∩ V) = μ (E i) * μ (r ⁻¹' U) := by
    have hh : μ.real (E i ∩ V) = μ.real (E i) * μ.real (r ⁻¹' U) := by
      rw [show μ.real (E i) = _ from h.count_law hc ht ht' i.val]
      exact h.count_joint hc ht ht' i.val hU
    apply_fun ENNReal.ofReal at hh
    rwa [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal,
      ofReal_measureReal] at hh
  change μ.real ({ω | count C t (r ω) ∈ B} ∩ V) = _
  rw [he, iUnion_inter,measureReal_def,measureReal_def,measureReal_def,
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      (fun i => (hm i).inter hv),measure_iUnion hd hm]
  simp_rw [hf]
  rw [ENNReal.tsum_mul_right,ENNReal.toReal_mul]

theorem restarted (h : Restart μ G C r) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    {U : Set Turns.Path} (hU : MeasurableSet U) :
    μ.real {ω | renewal C t (r ω) ∈ U} = μ.real (r ⁻¹' U) := by
  simpa using h.independent hc ht ht' Set.univ hU

/-- Independent increments, tested against arbitrary events at each block. -/
theorem mesh (h : Restart μ G C r) (hc : 0 < C) (hb : 0 < b) (hb' : b ≤ 1)
    (l : Mesh) (hl : allowed l) :
    μ.real (r ⁻¹' check C b l) =
      (l.map fun p => μ.real {ω | count C p.1 (r ω) ∈ p.2}).prod := by
  have aux (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (l : Mesh) (hl : allowed l) :
      μ.real (r ⁻¹' check C b l) = μ.real (r ⁻¹' check C 1 l) := by
    rw [← h.restarted hc hb hb' (check_meas C 1 l)]
    apply measureReal_congr
    filter_upwards [h.valid hc] with ω hω
    exact (check_restart hω hc hb hl)
  rw [aux b hb hb' l hl]
  clear aux
  induction l with
  | nil => simp [check]
  | cons p l ih =>
    rcases p with ⟨t,B⟩
    obtain ⟨ht,ht'⟩ : 0 < t ∧ t ≤ 1 := hl _ (List.mem_cons_self)
    have hl' : allowed l := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    rw [List.map_cons,List.prod_cons,← ih hl',← h.independent hc ht ht' B (check_meas C 1 l)]
    apply measureReal_congr
    filter_upwards [h.valid hc] with ω hω
    change r ω ∈ check C 1 ((t,B)::l) ↔ _
    simp [check,hω.one hc,check_restart hω hc ht hl']

/-- The joint probability mass function for any finite sequence of adjacent
multiplicative intervals with prescribed counts. -/
theorem poisson (h : Restart μ G C r) (hc : 0 < C) (hb : 0 < b) (hb' : b ≤ 1)
    (l : List (ℝ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ p.1 ≤ 1) :
    μ.real (r ⁻¹' check C b (l.map fun p => (p.1,{p.2}))) =
      (l.map fun p => mass p.1 p.2).prod := by
  have hh : allowed (l.map fun p => (p.1,{p.2})) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hl q hq
  rw [h.mesh hc hb hb' _ hh,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact h.count_law hc (hl p hp).1 (hl p hp).2 p.2

end Restart
assert_kernel_only Turns.check_meas
assert_kernel_only Turns.check_scale
assert_kernel_only Restart.independent
assert_kernel_only Restart.restarted
assert_kernel_only Restart.mesh
assert_kernel_only Restart.poisson
end TetraStereo.Engine.RingSaddle.Clock
end
