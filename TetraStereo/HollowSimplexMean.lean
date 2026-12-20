module

public import TetraStereo.HollowUniversal

@[expose] public section

/-! The first moment of an affine function on a simplex. Each barycentric
coordinate has mean at most 1/(k+1) by the pyramid bound. Their sum is one,
so equality holds for all of them. Singular lists have zero ambient mass. -/
noncomputable section
open Set MeasureTheory Module
namespace Hollow.Marked
open Diameter Facet
variable {k : ℕ} {Q : Set (Space k)}

theorem coord_mean_le (b : AffineBasis (Fin (k+1)) ℝ (Space k))
    (qe : Q = convexHull ℝ (range b)) (i : Fin (k+1)) :
    (∫ x in Q, b.coord i x) ≤ volume.real Q / ((k:ℝ)+1) := by
  by_cases kp : 0 < k
  case neg =>
    have eq : k = 0 := by omega
    subst k
    have c : ∀ x, b.coord i x = 1 := fun x => by
      rw [Subsingleton.elim x (b i),b.coord_apply_eq]
    simp_rw [c]
    simp
  have : Nontrivial (Fin (k+1)) := ⟨0,Fin.last k,by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega⟩
  let F := Q ∩ b.coord i ⁻¹' {(0:ℝ)}
  have cv : Convex ℝ Q := qe.symm ▸ convex_convexHull ℝ _
  have hc : IsCompact Q := qe.symm ▸ (finite_range b).isCompact_convexHull ℝ
  have hi : (interior Q).Nonempty := by
    rw [qe,interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact b.tot
  have hw := volume_positive hc hi
  have sub : range b ⊆ Q := qe.symm ▸ subset_convexHull ℝ _
  have v (j) : b j ∈ Q := sub (mem_range_self j)
  have cf : Convex ℝ F := cv.inter ((convex_singleton (0:ℝ)).affine_preimage _)
  have fn : F.Nonempty := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨b j, v j, b.coord_apply_ne hj.symm⟩
  have hull : convexHull ℝ (insert (b i) F) = Q := by
    apply Subset.antisymm (convexHull_min (insert_subset (v i) inter_subset_left) cv)
    conv_lhs => rw [qe]
    apply convexHull_mono
    rintro _ ⟨j,rfl⟩
    by_cases eq : i = j
    · exact Or.inl (congrArg b eq.symm)
    exact Or.inr ⟨v j,b.coord_apply_ne eq⟩
  have rng : ∀ x ∈ Q, b.coord i x ∈ Icc 0 (b.coord i (b i)) := by
    rw [b.coord_apply_eq,qe]
    have st : range b ⊆ b.coord i ⁻¹' Icc (0:ℝ) 1 := by
      rintro _ ⟨j,rfl⟩
      simp only [mem_preimage,b.coord_apply]
      split <;> simp
    exact fun _ hx => convexHull_min st ((convex_Icc _ _).affine_preimage _) hx
  have rk : finrank ℝ (Space k) = k := by simp [Space]
  have bm := chord_of_nested (nested_volume kp) hc cv hw (h := b.coord i)
    (fun x hx => (rng x hx).1) (v i)
  have l := (pyramid_moment (by rwa [rk] : 0 < finrank ℝ (Space k)) cv hi hc hw cf fn
    inter_subset_left (v i) (by rw [hull]; exact hc.isClosed) (h := b.coord i)
    (fun _ hx => hx.2) (by rw [b.coord_apply_eq]; norm_num) rng
    (by rw [hull,b.coord_apply_eq,one_mul]) bm 0).1
  simp only [Nat.add_zero,Nat.zero_add,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,rk] at l
  refine l.trans_eq ?_
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem coord_mean (b : AffineBasis (Fin (k+1)) ℝ (Space k))
    (qe : Q = convexHull ℝ (range b)) (i : Fin (k+1)) :
    (∫ x in Q, b.coord i x) = volume.real Q / ((k:ℝ)+1) := by
  have hc : IsCompact Q := qe.symm ▸ (finite_range b).isCompact_convexHull ℝ
  have le (j) (_ : j ∈ Finset.univ) := coord_mean_le b qe j
  refine (Finset.sum_eq_sum_iff_of_le le).mp ?_ i (Finset.mem_univ i)
  rw [← integral_finsetSum _ (f := fun j x => b.coord j x)
    (fun j _ => (b.coord j).continuous_of_finiteDimensional.continuousOn.integrableOn_compact hc)]
  simp_rw [b.sum_coord_apply_eq_one]
  rw [setIntegral_const,smul_eq_mul,mul_one,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  field_simp

theorem simplex_mean_list (V : Fin (k+1) → Space k) (h : Space k →ᵃ[ℝ] ℝ) :
    (∫ x in convexHull ℝ (range V), h x) =
      volume.real (convexHull ℝ (range V)) / ((k:ℝ)+1) * ∑ i, h (V i) := by
  let B := convexHull ℝ (range V)
  have hc : IsCompact B := (finite_range V).isCompact_convexHull ℝ
  by_cases full : (interior B).Nonempty
  case neg =>
    have ae := interior_ae_eq_of_null_frontier ((convex_convexHull ℝ (range V)).addHaar_frontier volume)
    have z : volume B = 0 := (measure_congr ae).symm.trans
      (by rw [show interior (convexHull ℝ (range V)) = ∅ from not_nonempty_iff_eq_empty.mp full,measure_empty])
    change (∫ x in B, h x) = volume.real B / _ * _
    rw [setIntegral_measure_zero _ z,measureReal_def,z]
    simp
  have sp := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp full
  have ai : AffineIndependent ℝ V := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ V (Fintype.card_fin _),
      ← direction_affineSpan,sp,AffineSubspace.direction_top]
    simp
  let b : AffineBasis (Fin (k+1)) ℝ (Space k) := ⟨V,ai,sp⟩
  have expand (x : Space k) : h x = ∑ i, b.coord i x * h (V i) := by
    have e := Finset.univ.map_affineCombination b (fun i => b.coord i x)
      (b.sum_coord_apply_eq_one x) h
    rw [b.affineCombination_coord_eq_self,Finset.affineCombination_eq_linear_combination
      _ _ _ (b.sum_coord_apply_eq_one x)] at e
    exact e
  have eq : (∫ x in B, h x) = ∫ x in B, ∑ i, b.coord i x * h (V i) :=
    integral_congr_ae (Filter.Eventually.of_forall expand)
  rw [eq,integral_finsetSum _ (f := fun i x => b.coord i x * h (V i))
    (fun i _ => ((b.coord i).continuous_of_finiteDimensional.mul continuous_const).continuousOn.integrableOn_compact hc),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,coord_mean b (Q := B) rfl]

theorem simplex_mean (y : Space k) (v : Fin k → Space k) (h : Space k →ᵃ[ℝ] ℝ) :
    (∫ x in convexHull ℝ (insert y (range v)), h x) =
      volume.real (convexHull ℝ (insert y (range v))) / ((k:ℝ)+1) * (h y + ∑ i, h (v i)) := by
  have s := simplex_mean_list (k := k) (Fin.cons y v) h
  rwa [Fin.range_cons,Fin.sum_univ_succ,Fin.cons_zero] at s

end Hollow.Marked
assert_kernel_only Hollow.Marked.coord_mean_le
assert_kernel_only Hollow.Marked.coord_mean
assert_kernel_only Hollow.Marked.simplex_mean_list
assert_kernel_only Hollow.Marked.simplex_mean
#print axioms Hollow.Marked.simplex_mean
