module

public import TetraStereo.Engine.RingRotorSplitRange
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Range of the logarithmic schedule
The two extrema include the empty prefix. When both values coincide we
must still use a nonempty block in the estimate of the denominator. -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Mirror
open Real

def height (u : List ℝ) := (u.map Real.log).sum
def heights (rs : List ℝ) := {x : ℝ | ∃ u : List ℝ, u <+: rs ∧ x = height u}

theorem extrema (rs : List ℝ) :
    ∃ M m, IsGreatest (heights rs) M ∧ IsLeast (heights rs) m := by
  classical
  have h (u : List ℝ) : u ∈ rs.inits.toFinset ↔ u <+: rs := by
    rw [List.mem_toFinset, List.mem_inits]
  have hn : rs.inits.toFinset.Nonempty := ⟨[], (h []).mpr ⟨rs, rfl⟩⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image _ height hn
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image _ height hn
  refine ⟨height v, height u, ⟨⟨v,(h v).mp hv,rfl⟩,?_⟩, ⟨⟨u,(h u).mp hu,rfl⟩,?_⟩⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact hmax s ((h s).mpr hs)
  · rintro _ ⟨s,hs,rfl⟩
    exact hmin s ((h s).mpr hs)

theorem exp_height {u : List ℝ} (h : ∀ r ∈ u, 0 < r) :
    exp (2*height u) = u.prod^2 := by
  have hp : exp (height u) = u.prod := by
    induction u with
    | nil => simp [height]
    | cons r rs ih =>
      rw [List.forall_mem_cons] at h
      simp [height, exp_add, exp_log h.1, show exp (List.map log rs).sum = rs.prod from ih h.2]
  rw [two_mul, exp_add, hp, sq]

theorem height_flip (u : List ℝ) : height (flip u) = -height u := by
  induction u with
  | nil => simp [height, flip]
  | cons r rs ih =>
    change height (1/r :: flip rs) = _
    simp only [height, List.map_cons, List.sum_cons, one_div, log_inv] at *
    rw [ih]
    ring

variable {a t M m : ℝ} {rs : List ℝ}

theorem before_extrema (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t)
    (h : ∀ r ∈ rs, 0 < r) (hM : IsGreatest (heights rs) M)
    (hm : IsLeast (heights rs) m) :
    1 - remGap a t rs ≤ (4 * (rs.length : ℝ) + 1)^2 * t * exp (2*(M-m)) := by
  rw [mul_sub, sub_eq_add_neg (2*M), exp_add]
  apply before_range ha ha' ht h
  · intro u v he
    rw [he, List.forall_mem_append] at h
    rw [← exp_height h.1, exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hM.2 ⟨u,⟨v,he.symm⟩,rfl⟩) (by norm_num)
  · intro u v he
    have hf := flip_pos h
    rw [he, List.forall_mem_append] at hf
    have hu : flip u <+: rs := by
      refine ⟨flip v, ?_⟩
      rw [← flip_twice rs, he]
      simp [flip]
    have hl := hm.2 (show height (flip u) ∈ heights rs from ⟨flip u,hu,rfl⟩)
    rw [height_flip] at hl
    rw [← exp_height hf.1, exp_le_exp]
    linarith


theorem after_extrema (ha : 0 ≤ a) (ht : 0 < t) (hn : rs ≠ [])
    (h : ∀ r ∈ rs, 0 < r) (hM : IsGreatest (heights rs) M)
    (hm : IsLeast (heights rs) m)
    (hc : ∀ r ∈ rs, a * (t * weight a r) / r ≤ 2) :
    remGap a t rs ≤ 1 / (1 + t/2 * exp (2*(M-m))) := by
  have hc' := fun r hr => (div_le_iff₀ (h r hr)).mp (hc r hr)
  by_cases heq : M = m
  · have hh : ∀ x ∈ heights rs, x = m := fun x hx =>
      le_antisymm ((hM.2 hx).trans heq.le) (hm.2 hx)
    have hr := hh _ ⟨rs,List.prefix_refl rs,rfl⟩
    have hz : 0 = m := by simpa [height] using hh _ ⟨[],⟨rs,rfl⟩,rfl⟩
    rw [heq, sub_self, hz, ← hr, exp_height h]
    simpa using upper_excursion ha ht [] rs [] hn (by simpa using h) (by simpa using hc')
  obtain ⟨u,hu,hu'⟩ := hm.1
  obtain ⟨v,hv,hv'⟩ := hM.1
  rcases List.prefix_or_prefix_of_prefix hu hv with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · have hw : w ≠ [] := by
      rintro rfl
      exact heq (by simpa using hv'.trans (by rw [List.append_nil, hu']))
    obtain ⟨s,rfl⟩ := hv
    rw [List.append_assoc] at h hc' ⊢
    have hp : ∀ r ∈ w, 0 < r := fun r hr => h _ (by simp [hr])
    have hh : M-m = height w := by rw [hv',hu']; simp [height]
    rw [hh, exp_height hp]
    exact upper_excursion ha ht u w s hw h hc'
  · have hw : w ≠ [] := by
      rintro rfl
      exact heq (by simpa using hv'.trans (by rw [hu',List.append_nil]))
    obtain ⟨s,rfl⟩ := hu
    rw [List.append_assoc] at h hc' ⊢
    have hp : ∀ r ∈ w, 0 < r := fun r hr => h _ (by simp [hr])
    have hh : M-m = height (flip w) := by rw [hv',hu',height_flip]; simp [height]
    rw [hh, exp_height (flip_pos hp)]
    exact lower_excursion ha ht v w s hw h hc'

end TetraStereo.Engine.RingSaddle.Mirror
