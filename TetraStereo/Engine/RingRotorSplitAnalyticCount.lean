module

public import TetraStereo.Engine.RingRotorSplitAnalyticCountPoles

@[expose] public section

/-!
# Identifying a known finite length from 2N−1 readings

Interpolate a denominator difference or first variation at the poles.
Its zero constant coefficient rules out strict single sign of the
cross numerator there. This also treats a general tangent vector.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Inverse.Count
open Bridge Polynomial Finset

private theorem same_sign {E : ℝ[X]} (h : ∀ t : ℝ, t < 0 → E.eval t ≠ 0)
    {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < E.eval a * E.eval b := by
  have hno : (0:ℝ) ∉ (fun t => E.eval t) '' Set.Iio 0 := by
    rintro ⟨t,ht,he⟩
    exact h t ht he
  rcases lt_or_gt_of_ne (h a ha) with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (h b hb) with h₂|h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact False.elim <| hno <| isPreconnected_Iio.intermediate_value
      (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb) E.continuousOn ⟨h₁.le,h₂.le⟩
  · exact False.elim <| hno <| isPreconnected_Iio.intermediate_value
      (Set.mem_Iio.mpr hb) (Set.mem_Iio.mpr ha) E.continuousOn ⟨h₂.le,h₁.le⟩
  · exact mul_pos h₁ h₂

private theorem at_zero {l : List Pair} (hl : l ≠ []) {B : ℝ[X]}
    (hB : B.degree < (l.length : WithBot ℕ)) :
    B.eval 0 = ∑ t ∈ nodes l, Lagrange.nodalWeight (nodes l) id t * (0-t)⁻¹ * B.eval t := by
  rw [← nodes_card hl] at hB
  have he := Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hB
  have hn : ∀ i ∈ nodes l, (0:ℝ) ≠ id i := fun i hi => (pole_sign hl (node_eq hi)).1.ne'
  have hh := Lagrange.eval_interpolate_not_at_node (fun i => B.eval (id i)) hn
  rw [← he,nodes_poly hl,den_zero,one_mul] at hh
  exact hh

private theorem component {u v t y b : ℝ} (hu : 0 < u * v) (ht : t < 0)
    (hy : 0 < y * (u * b)) : 0 < y * (v⁻¹ * (0 - t)⁻¹ * b) := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hu.ne'
  have ht' := ht.ne
  convert div_pos hy (mul_pos hu (sub_pos.mpr ht)) using 1
  field_simp

theorem tangent_zero {l : List Pair} (hl : l ≠ []) {s : Finset ℝ}
    (hs : ∀ x ∈ s, 0 < x) (hc : s.card = 2*l.length - 1)
    {A B : ℝ[X]} (hA : A.degree < (l.length : WithBot ℕ))
    (hB : B.degree < (l.length : WithBot ℕ)) (hz : B.eval 0 = 0)
    (hr : ∀ x ∈ s, (frac l).P.eval x * B.eval x = A.eval x * (frac l).Q.eval x) :
    (frac l).P * B - A * (frac l).Q = 0 := by
  let E := (frac l).P * B - A * (frac l).Q
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  have hd : E.degree < ((l.length + l.length : ℕ) : WithBot ℕ) := by
    rw [Nat.cast_add]
    apply (degree_sub_le _ _).trans_lt
    apply max_lt
    · apply (degree_mul_le _ _).trans_lt
      exact (add_le_add_left (degrees l).1.le _).trans_lt
        (WithBot.add_lt_add_left (by simp) hB)
    · apply (degree_mul_le _ _).trans_lt
      rw [(degrees l).2.1,add_comm]
      exact WithBot.add_lt_add_left (by simp) hA
  by_contra hne
  have hneg : ∀ t : ℝ, t < 0 → E.eval t ≠ 0 := by
    intro t ht he
    have hnot : t ∉ s := fun hi => (hs t hi).not_ge ht.le
    have hcard : (insert t s).card = l.length + l.length := by
      rw [card_insert_of_notMem hnot]
      omega
    apply hne
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (insert t s) (hcard.symm ▸ hd : E.degree < _)
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact he
    · simp [E,hr x hx]
  have he := (at_zero hl hB).symm.trans hz
  have hm := congrArg (fun a => E.eval (-1) * a) he
  rw [mul_zero,Finset.mul_sum] at hm
  apply ne_of_gt _ hm
  apply Finset.sum_pos _ (Finset.card_pos.mp ((nodes_card hl).symm ▸ hn))
  intro t ht
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal ht,nodes_poly hl,id_eq]
  obtain ⟨htn,hp⟩ := pole_sign hl (node_eq ht)
  apply component hp htn
  simpa [E,node_eq ht] using same_sign hneg (by norm_num : (-1:ℝ) < 0) htn

/-- The exact sample set can be placed anywhere on the positive half-line. -/
theorem samples {l m : List Pair} (hl : l ≠ []) (hlen : m.length = l.length)
    {s : Finset ℝ} (hs : ∀ x ∈ s, 0 < x) (hc : s.card = 2*l.length - 1) :
    (∀ x ∈ s, record l x = record m x) ↔ code l = code m := by
  rw [← finite_iff]
  refine ⟨fun hr => ?_, fun h x hx => h x (hs x hx)⟩
  obtain ⟨hp,hq,hm⟩ := degrees l
  obtain ⟨hp',hq',hm'⟩ := degrees m
  rw [hlen] at hp' hq'
  have hA := (degree_sub_le _ _).trans_lt (max_lt hp' hp)
  have hB := (degree_sub_lt_left (hq'.trans hq.symm) hm'.ne_zero
    (hm'.leadingCoeff.trans hm.leadingCoeff.symm)).trans_eq hq'
  have ht := tangent_zero hl hs hc hA hB (by simp [den_zero]) (by
    intro x hx
    have he := hr x hx
    have h := hs x hx
    rw [represented l h,represented m h,
      div_eq_div_iff (nonneg l h.le).2.ne' (nonneg m h.le).2.ne'] at he
    simp only [eval_sub]
    linarith)
  intro x hx
  rw [represented l hx,represented m hx,
    div_eq_div_iff (nonneg l hx.le).2.ne' (nonneg m hx.le).2.ne']
  have he := congrArg (eval x) ht
  simp only [eval_zero,eval_sub,eval_mul] at he
  linarith

assert_kernel_only tangent_zero
assert_kernel_only samples
end TetraStereo.Engine.RingSaddle.Inverse.Count
end
