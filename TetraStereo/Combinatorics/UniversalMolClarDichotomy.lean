module

public import TetraStereo.Combinatorics.UniversalMolClarComplement

@[expose] public section

/-! # All one-axis fibers finite, or one containing a circle

The observations divide by the total squared amplitude. A chart
sets an amplitude at a chosen nonzero outcome to one. The circle
in the alternative has a continuous injective parametrization in
that chart, and the template intensity is a single fixed vector.
-/
namespace TetraStereo.Clar.Frame
open Module Submodule Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {W : Submodule ℂ (I → ℂ)}

def energy (u : I → ℂ) := ∑ i, Complex.normSq (u i)
def probability (u : I → ℂ) (i : I) := Complex.normSq (u i) / energy u

def fiber (W : Submodule ℂ (I → ℂ)) (j : I) (p : I → ℝ) :=
  {x : W | x.val j = 1 ∧ probability x.val = p}

theorem energy_pos {u : I → ℂ} {j : I} (ne : u j ≠ 0) : 0 < energy u :=
  sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,mem_univ _,Complex.normSq_pos.mpr ne⟩

theorem rescale {u : I → ℂ} {c : ℂ} (hc : c ≠ 0) :
    probability (c • u) = probability u := by
  funext i
  simp only [probability,energy,Pi.smul_apply,smul_eq_mul,map_mul,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Complex.normSq_pos.mpr hc).ne'

theorem representative {u : W} {j : I} (h : u.val j ≠ 0) :
    (u.val j)⁻¹ • u ∈ fiber W j (probability u.val) := by
  refine ⟨?_,rescale (inv_ne_zero h)⟩
  simp [h]

omit [Fintype I] in
theorem unique_representative {u v : W} {j : I} (a : u.val j = 1) (b : v.val j = 1)
    (h : ∃ c : ℂ, v = c • u) : v = u := by
  obtain ⟨c,rfl⟩ := h
  have e : c = 1 := by simpa [a] using b
  rw [e,one_smul]

theorem calibrated (W : Submodule ℂ (I → ℂ)) (j : I) (p : I → ℝ) :
    Calibrated (coordinates W) (fun x : fiber W j p => x.val) := by
  refine ⟨⟨coordinates W j,fun s => s.property.1⟩,fun i => ⟨(p i / p j : ℝ),?_⟩⟩
  intro s
  change conj (s.val.val i) * s.val.val i = _
  have hp := s.property.2
  have hj := s.property.1
  have e := (energy_pos (u := s.val.val) (j := j) (by rw [hj];exact one_ne_zero)).ne'
  rw [← Complex.normSq_eq_conj_mul_self,← congrFun hp i,← congrFun hp j,probability,probability,hj,map_one]
  congr 1
  field_simp

theorem bounded (h : Intersecting (coordinates W)) (j : I) (p : I → ℝ) :
    ∃ T : Finset W, (T : Set W) = fiber W j p ∧ T.card ≤ bound (finrank ℂ W) := by
  by_cases e : (fiber W j p).Nonempty
  · obtain ⟨v,hv⟩ := e
    have ne : v ≠ 0 := by rintro rfl;exact zero_ne_one hv.1
    let : Nontrivial W := ⟨v,0,ne⟩
    exact finite_set h Module.finrank_pos (calibrated W j p)
  · exact ⟨∅,by rw [coe_empty,Set.not_nonempty_iff_eq_empty.mp e],by simp⟩

abbrev Phase := {z : ℂ // Complex.normSq z = 1}

theorem phase_infinite : Infinite Phase := by
  have ne (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
    intro e
    have bad := congrArg Complex.im e
    simp at bad
  let f : ℝ → Phase := fun t => ⟨((t : ℂ) - Complex.I)/(t + Complex.I),by
    rw [map_div₀,div_eq_iff (Complex.normSq_pos.mpr (ne t)).ne']
    simp [Complex.normSq_apply]⟩
  apply Infinite.of_injective f
  intro u v h
  have e := (div_eq_div_iff (ne u) (ne v)).mp (congrArg Subtype.val h)
  apply Complex.ofReal_injective
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show 2 * Complex.I ≠ 0 by simp)
  rw [mul_zero]
  linear_combination e

def HasCircle (W : Submodule ℂ (I → ℂ)) :=
  ∃ (j : I) (p : I → ℝ) (f : Phase → W), Continuous f ∧ Function.Injective f ∧
    ∀ z, f z ∈ fiber W j p

theorem circle (hw : RealSpace W) (bad : ¬Intersecting (coordinates W)) : HasCircle W := by
  obtain ⟨u,hu,v,hv,_,_,nu,nv,sep⟩ := disjoint_real hw bad
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nu
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nv
  have a : u j ≠ 0 := hj
  have b : v k ≠ 0 := hk
  let f (z : Phase) : W := ⟨(u j)⁻¹ • (u + z.val • v),
    smul_mem _ _ (add_mem hu (smul_mem _ _ hv))⟩
  refine ⟨j,probability (u+v),f,?_,?_,?_⟩
  · apply Continuous.subtype_mk
    change Continuous (fun z : Phase => (u j)⁻¹ • (u + z.val • v))
    fun_prop
  · intro z w e
    have h := congrArg (fun x : W => x.val k) e
    have t : (u j)⁻¹ * (u k + z.val * v k) = (u j)⁻¹ * (u k + w.val * v k) := h
    exact Subtype.ext (mul_right_cancel₀ b (add_left_cancel (mul_left_cancel₀ (inv_ne_zero a) t)))
  · intro z
    refine ⟨by simp [f,(sep j).resolve_left a,a],?_⟩
    change probability ((u j)⁻¹ • (u + z.val • v)) = _
    rw [rescale (inv_ne_zero a)]
    have sq (i : I) : Complex.normSq ((u + z.val • v) i) = Complex.normSq ((u+v) i) := by
      rcases sep i with h|h <;> simp [h,z.property]
    funext i
    simp only [probability,energy,sq]

theorem circle_infinite (h : HasCircle W) :
    ∃ j p, (fiber W j p).Infinite := by
  obtain ⟨j,p,f,_,inj,inc⟩ := h
  let := phase_infinite
  exact ⟨j,p,(Set.infinite_range_of_injective inj).mono (Set.range_subset_iff.mpr inc)⟩

theorem dichotomy (h : RealSpace W) :
    ((∀ j p, (fiber W j p).Finite) ↔ IdentifiesReal W) ∧
    (IdentifiesReal W ∨ HasCircle W) := by
  rw [real_iff h]
  constructor
  · constructor
    · intro fin
      by_contra bad
      obtain ⟨j,p,no⟩ := circle_infinite (circle h bad)
      exact no (fin j p)
    · intro cp j p
      obtain ⟨T,e,_⟩ := bounded cp j p
      rw [← e]
      exact T.finite_toSet
  · exact or_iff_not_imp_left.mpr (circle h)

assert_kernel_only bounded
assert_kernel_only phase_infinite
assert_kernel_only circle
assert_kernel_only dichotomy
end
end TetraStereo.Clar.Frame
