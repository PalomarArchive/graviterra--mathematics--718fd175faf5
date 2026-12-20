module

public import TetraStereo.HollowDiameter

@[expose] public section

/-! Existence of a longest lattice chord in an arbitrary direction.
Minimize the reciprocal scale on a compact window of the difference set.
This simultaneously shows that the chosen direction generates the whole
lattice on its line, by subtracting the integer part of any competing step. -/
open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace Hollow.Diameter

variable {d : ℕ} {K : Set (Space d)} {v : Space d} {L : ℝ}

theorem lattice_punctured : IsClosed (Lattice d \ {0}) := by
  let ι : (Fin d → ℤ) → Space d := fun z i => z i
  have emb : IsClosedEmbedding ι := IsClosedEmbedding.piMap
    (fun _ : Fin d => Int.isClosedEmbedding_coe_real)
  have eq : Lattice d \ {0} = ι '' ({0}ᶜ : Set (Fin d → ℤ)) := by
    have z : ι 0 = 0 := by ext; simp [ι]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u,rfl⟩,h⟩
      exact ⟨u,fun hu => h ((congrArg ι hu).trans z), rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨⟨u,rfl⟩,fun h => hu (emb.injective (Eq.trans h z.symm))⟩
  rw [eq]
  exact emb.isClosedMap _ (isClosed_discrete _)

def Primitive (v : Space d) : Prop :=
  v ∈ Lattice d ∧ v ≠ 0 ∧ ∀ r : ℝ, r • v ∈ Lattice d → ∃ m : ℤ, r = m

theorem primitive (h : Bound K L) (hl : 0 < L) (hv : v ∈ Lattice d)
    (nz : v ≠ 0) (chord : L • v ∈ K - K) : Primitive v := by
  refine ⟨hv,nz,fun r hr => ⟨⌊r⌋,?_⟩⟩
  refine le_antisymm ?_ (Int.floor_le r)
  by_contra! lt
  have pos := sub_pos.mpr lt
  have member : (r-⌊r⌋:ℝ) • v ∈ Lattice d := by
    rw [sub_smul]
    obtain ⟨u,hu⟩ := hr
    obtain ⟨w,hw⟩ := hv
    rw [← hu,← hw]
    refine ⟨fun i => u i - ⌊r⌋ * w i,?_⟩
    ext i
    simp
  have up := h _ member (smul_ne_zero pos.ne' nz) (L/(r-⌊r⌋))
    (by rwa [smul_smul,div_mul_cancel₀ L pos.ne'])
  have b := (div_le_iff₀ pos).mp up
  exact b.not_gt (mul_lt_of_lt_one_right hl (by linarith [Int.lt_floor_add_one r]))

theorem nonempty_chord (hd : 0 < d) (full : (interior K).Nonempty) :
    ∃ t > (0:ℝ), ∃ v ∈ Lattice d \ {0}, t • v ∈ K - K := by
  obtain ⟨x,hx⟩ := full
  have ne : (1 : Space d) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h ⟨0, hd⟩ : (1:ℝ) = 0)
  have co : Continuous (fun r : ℝ => r • (1:Space d) + x) := by fun_prop
  have tend : Tendsto (fun r : ℝ => r • (1:Space d) + x) (𝓝 0) (𝓝 x) := by
    simpa using co.tendsto 0
  obtain ⟨t,ht,mem⟩ := (tend.eventually_mem (mem_interior_iff_mem_nhds.mp hx)).exists_gt
  refine ⟨t,ht,1,⟨⟨1,by ext; simp⟩,ne⟩,?_⟩
  simpa using sub_mem_sub mem (interior_subset hx)

theorem peak (hd : 0 < d) (hk : IsCompact K) (full : (interior K).Nonempty) :
    ∃ L > (0:ℝ), Bound K L ∧ ∃ v : Space d, Primitive v ∧ L • v ∈ K - K := by
  obtain ⟨t,ht,v,hv,c⟩ := nonempty_chord hd full
  let W := (Icc 0 t⁻¹ ×ˢ (K - K)) ∩
    ((fun p : ℝ × Space d => p.1 • p.2) ⁻¹' (Lattice d \ {0}))
  have diff : IsCompact (K - K) := by
    have eq : K - K = (fun z : Space d × Space d => z.1 - z.2) '' (K ×ˢ K) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x,hx,y,hy,rfl⟩
        exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
      · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
        exact sub_mem_sub hx hy
    rw [eq]
    exact (hk.prod hk).image (continuous_fst.sub continuous_snd)
  have hc : IsCompact W := (isCompact_Icc.prod diff).inter_right
    (lattice_punctured.preimage (continuous_fst.smul continuous_snd))
  have hn : W.Nonempty := by
    refine ⟨(t⁻¹,t • v),⟨⟨(inv_pos.mpr ht).le,le_rfl⟩,c⟩,?_⟩
    change t⁻¹ • (t • v) ∈ Lattice d \ {0}
    rwa [inv_smul_smul₀ ht.ne']
  obtain ⟨⟨s,y⟩,⟨⟨⟨sl,su⟩,hy⟩,⟨lat,nz⟩⟩,small⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  change s • y ∈ Lattice d at lat
  change s • y ≠ 0 at nz
  have sp : 0 < s := lt_of_le_of_ne sl (fun e => nz (by rw [← e,zero_smul]))
  have b : Bound K s⁻¹ := by
    intro w hw ne r hr
    by_contra! gt
    have rp := (inv_pos.mpr sp).trans gt
    have less : r⁻¹ < s := (inv_lt_comm₀ rp sp).mpr gt
    have mem : (r⁻¹,r • w) ∈ W := by
      refine ⟨⟨⟨(inv_pos.mpr rp).le,less.le.trans su⟩,hr⟩,?_⟩
      change r⁻¹ • (r • w) ∈ Lattice d \ {0}
      rw [inv_smul_smul₀ rp.ne']
      exact ⟨hw,ne⟩
    exact less.not_ge (small mem)
  have h : s⁻¹ • (s • y) ∈ K - K := by rwa [inv_smul_smul₀ sp.ne']
  exact ⟨s⁻¹,inv_pos.mpr sp,b,_,primitive b (inv_pos.mpr sp) lat nz h,h⟩

end Hollow.Diameter

assert_kernel_only Hollow.Diameter.lattice_punctured
assert_kernel_only Hollow.Diameter.primitive
assert_kernel_only Hollow.Diameter.nonempty_chord
assert_kernel_only Hollow.Diameter.peak
#print axioms Hollow.Diameter.peak

namespace Hollow.Diameter

variable {d j : ℕ} {K : Set (Space d)} {L T : ℝ}

/-- Componentwise floor gives compact representatives in every dimension. -/
theorem periodic : Chord.Periodic (Lattice d) := by
  refine ⟨⟨0,by ext; simp⟩,Icc (0:Space d) 1,isCompact_Icc,fun z => ?_⟩
  refine ⟨fun i => z i - ⌊z i⌋,⟨fun i => sub_nonneg.mpr (Int.floor_le _),?_⟩,?_⟩
  · intro i
    change z i - ⌊z i⌋ ≤ 1
    linarith [Int.lt_floor_add_one (z i)]
  · rintro _ ⟨p,rfl⟩
    exact ⟨fun i => ⌊z i⌋ + p i, by ext; simp⟩

/-- Any hollow body admits all the integral torus bounds up to T. -/
theorem hollow_torus (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice d) (interior K))
    (bound : Bound K L) (le : L ≤ T) (hj : 0 < j) (tj : (j:ℝ) ≤ T) :
    (j:ℝ) * volume.real K ≤ T^d := by
  have tp : 0 < T := lt_of_lt_of_le (by exact_mod_cast hj) tj
  have b : Bound K T := fun v hv nz r hr => (bound v hv nz r hr).trans le
  exact torus cv full b tp le_rfl hj
    (tj.trans (le_mul_of_one_le_left tp.le (Chord.hollow_radius periodic full cv hol)))

/-- The reflection bound, with no covering radius hypothesis. -/
theorem reflection (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice d) (interior K)) (bound : Bound K L)
    (le : L ≤ T) (two : 2 ≤ T) : 2 * volume.real K ≤ T^d := by
  simpa using hollow_torus cv full hol bound le (j:=2) (by decide) (by simpa)

end Hollow.Diameter

assert_kernel_only Hollow.Diameter.periodic
assert_kernel_only Hollow.Diameter.hollow_torus
assert_kernel_only Hollow.Diameter.reflection
#print axioms Hollow.Diameter.reflection
