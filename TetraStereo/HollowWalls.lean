module

public import TetraStereo.HollowSimplex

@[expose] public section

/-! A topological facet argument for finite systems of affine inequalities.
No regularity of the enlarging convex set is needed. -/
noncomputable section
namespace Hollow.Simplex
open Set Filter Topology
variable {n : ℕ} {ι : Type*} [Finite ι]

def walls (A : ι → Vec n → ℝ) : Set (Vec n) := {x | ∀ i, 0 ≤ A i x}

def ray (w x : Vec n) (t : ℝ) : Vec n := w + t • (w - x)

theorem along (w x : Vec n) : Tendsto (ray w x) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  have h : Continuous (ray w x) := by unfold ray; fun_prop
  have he : ray w x 0 = w := by simp [ray]
  have hv : Tendsto (ray w x) (𝓝[>] (0 : ℝ)) (𝓝 (ray w x 0)) := h.continuousWithinAt
  rwa [he] at hv

theorem wall_interior {A : ι → Vec n → ℝ} (cont : ∀ i, Continuous (A i))
    {x : Vec n} (h : ∀ i, 0 < A i x) : x ∈ interior (walls A) := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ A i y
  exact eventually_all.mpr fun i =>
    ((cont i).continuousAt.eventually (lt_mem_nhds (h i))).mono fun _ hy => le_of_lt hy

def LinearOnRays (A : ι → Vec n → ℝ) : Prop :=
  ∀ i w x t, A i (ray w x t) = A i w + t * (A i w - A i x)

omit [Finite ι] in
theorem strict_walls {A : ι → Vec n → ℝ} (aff : LinearOnRays A)
    {p : Vec n} (hp : ∀ i, 0 < A i p) {x : Vec n} (hx : x ∈ interior (walls A)) :
    ∀ i, 0 < A i x := by
  have hv := (along x p).eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,hw⟩ := (Eventually.and self_mem_nhdsWithin hv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    t ∈ Ioi 0 ∧ ray x p t ∈ walls A).exists
  intro i
  have hi := hw i
  rw [aff] at hi
  change 0 < t at ht
  by_contra! h
  nlinarith [mul_neg_of_pos_of_neg ht (show A i x - A i p < 0 by linarith [hp i])]

theorem enter {K : Set (Vec n)} (conv : Convex ℝ K) {w x : Vec n}
    (hx : x ∈ K) {t : ℝ} (ht : 0 < t) (hw : ray w x t ∈ interior K) :
    w ∈ interior K := by
  have hp : 0 < 1 + t := by linarith
  have h := conv.combo_interior_self_mem_interior hw hx
    (show 0 < 1/(1+t) by positivity) (show 0 ≤ t/(1+t) by positivity)
    (by rw [← add_div,div_self hp.ne'])
  have he : (1/(1+t)) • ray w x t + (t/(1+t)) • x = w := by
    ext i
    simp only [ray, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rwa [he] at h

theorem beyond {A : ι → Vec n → ℝ} (cont : ∀ i, Continuous (A i))
    (aff : LinearOnRays A) {K : Set (Vec n)} (conv : Convex ℝ K)
    (sub : walls A ⊆ K) {i : ι} {w x : Vec n} (on : A i w = 0)
    (other : ∀ j, j ≠ i → 0 < A j w) (hx : x ∈ K) (bad : A i x < 0) :
    w ∈ interior K := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 < A j (ray w x t) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : j = i
    · subst j
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [aff,on,zero_sub,zero_add]
      exact mul_pos ht (neg_pos.mpr bad)
    exact ((cont j).continuousAt.tendsto.comp (along w x)).eventually
      (lt_mem_nhds (other j h))
  obtain ⟨t,ht,ht'⟩ := (Eventually.and self_mem_nhdsWithin he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    t ∈ Ioi 0 ∧ ∀ j, 0 < A j (ray w x t)).exists
  exact enter conv hx ht (interior_mono sub (wall_interior cont ht'))

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.wall_interior
assert_kernel_only Hollow.Simplex.strict_walls
assert_kernel_only Hollow.Simplex.beyond
