module

public import TetraStereo.Engine.RingRotorSplitLimit

@[expose] public section

/-!
# Deterministic bounds from clock excursions

The squared exponential of an excursion is a squared block product. The
argument works on products without constructing the log path. The scalar
denominator recursion avoids choosing a matrix path at adjacent indices.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Mirror
open Bridge

def den (a t : ℝ) : List ℝ → ℝ
  | [] => 1
  | r :: rs => (1 + t * weight a r + t * weight a r * (pair a t rs).1) * den a t rs

def remGap (a t : ℝ) (rs : List ℝ) := t * gap a t (pair a t rs).1 (pair a t rs).2

variable {a t : ℝ}

theorem den_one (ha : 0 ≤ a) (ht : 0 < t) {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r) :
    1 ≤ den a t rs := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hs : ∀ s ∈ rs, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hx := nonneg ha ht hs
    have he := epos ha ht (h r (List.mem_cons_self ..))
    rw [den]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (ih hs)

theorem den_append (ha : 0 ≤ a) (ht : 0 < t) (u v : List ℝ)
    (h : ∀ r ∈ u ++ v, 0 < r) : den a t v ≤ den a t (u ++ v) := by
  induction u with
  | nil => exact le_rfl
  | cons r u ih =>
    rw [List.cons_append] at h ⊢
    have hs : ∀ s ∈ u ++ v, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hx := nonneg ha ht hs
    have he := epos ha ht (h r (List.mem_cons_self ..))
    rw [den]
    exact (ih hs).trans (le_mul_of_one_le_left (zero_le_one.trans (den_one ha ht hs))
      (by nlinarith))

theorem prefix_den (ha : 0 ≤ a) (ht : 0 < t) (u v : List ℝ)
    (h : ∀ r ∈ u ++ v, 0 < r) :
    u.prod ^ 2 ≤ (1 + (pair a t (u ++ v)).1) * den a t (u ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.prod_nil, one_pow] at *
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (nonneg ha ht h))
      (den_one ha ht h)
  | cons r u ih =>
    rw [List.cons_append] at h ⊢
    have hs : ∀ s ∈ u ++ v, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hx := nonneg ha ht hs
    have hr := h r (List.mem_cons_self ..)
    have he := epos ha ht hr
    have hd := zero_le_one.trans (den_one ha ht hs)
    rw [List.prod_cons, mul_pow, den, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hs) (sq_nonneg r)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd
    dsimp only [pair, step]
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [sq_nonneg a, show 0 ≤ r*a by positivity,
      show 0 ≤ t*weight a r*a^2*(pair a t (u++v)).1 by positivity,
      he.le, show 0 ≤ t*weight a r*(pair a t (u++v)).1 by positivity]

theorem block_den (ha : 0 ≤ a) (ht : 0 < t) (u v w : List ℝ) (hv : v ≠ [])
    (h : ∀ r ∈ u ++ (v ++ w), 0 < r) : 1 + t/2 * v.prod ^ 2 ≤ den a t (u ++ (v ++ w)) := by
  refine le_trans ?_ (den_append ha ht u (v ++ w) h)
  cases v with
  | nil => contradiction
  | cons r v =>
    have h' : ∀ s ∈ r :: (v ++ w), 0 < s := fun s hm => h _ (List.mem_append_right _ hm)
    have hs : ∀ s ∈ v ++ w, 0 < s := fun s hm => h' _ (List.mem_cons_of_mem _ hm)
    have hr := h' r (List.mem_cons_self ..)
    have he := epos ha ht hr
    have hw : t / 2 * r^2 ≤ t * weight a r := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      unfold weight
      nlinarith only [sq_nonneg a, sq_nonneg (a*r), show 0 ≤ a*r by positivity]
    rw [List.prod_cons, mul_pow, ← mul_assoc, List.cons_append, den]
    have he' := (mul_le_mul_of_nonneg_right hw (sq_nonneg v.prod)).trans
      (mul_le_mul_of_nonneg_left (prefix_den ha ht v w hs) he.le)
    nlinarith only [he', den_one ha ht hs]

theorem rem_den (ha : 0 ≤ a) (ht : 0 < t) {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r)
    (hc : ∀ r ∈ rs, a * (t * weight a r) ≤ 2 * r) :
    remGap a t rs * den a t rs ≤ 1 := by
  induction rs with
  | nil =>
    simp only [remGap, pair, gap, zero_add, ← sq, add_sub_cancel_right, den, mul_one]
    exact (mul_one_div_cancel ht.ne').le
  | cons r rs ih =>
    have hs : ∀ s ∈ rs, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hx := nonneg ha ht hs
    have hy := nonneg ha ht (flip_pos hs)
    rw [forward_flip a t hs] at hy
    have hg := (gap_bounds ha ht hs).1
    have hd := zero_le_one.trans (den_one ha ht hs)
    have he := epos ha ht (h r (List.mem_cons_self ..))
    have hc' := hc _ (List.mem_cons_self ..)
    have hi := ih hs (fun s hm => hc s (List.mem_cons_of_mem _ hm))
    unfold remGap at hi
    dsimp only [remGap, pair, den]
    rw [mirror_identity ht he rfl hx hy]
    generalize t * weight a r = e at he hc' ⊢
    generalize (pair a t rs).1 = x at hx hg hi ⊢
    generalize (pair a t rs).2 = y at hy hg hi ⊢
    have h1 : 0 < 1+e+e*x := by positivity
    have h2 : 0 < r^2+e+e*y := by positivity
    have hk : (r-a*e)^2 ≤ r^2+e+e*y := by
      nlinarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ a*e by positivity),
        he.le, show 0 ≤ e*y by positivity]
    calc
      _ = ((r-a*e)^2 / (r^2+e+e*y)) * (t * gap a t x y * den a t rs) := by
        field_simp
      _ ≤ 1 * 1 := mul_le_mul ((div_le_iff₀ h2).mpr (by simpa using hk))
        hi (by positivity) zero_le_one
      _ = 1 := one_mul _

/-- Any positive-length contiguous block may be used. -/
theorem upper_excursion (ha : 0 ≤ a) (ht : 0 < t) (u v w : List ℝ) (hv : v ≠ [])
    (h : ∀ r ∈ u ++ (v ++ w), 0 < r)
    (hc : ∀ r ∈ u ++ (v ++ w), a * (t * weight a r) ≤ 2 * r) :
    remGap a t (u ++ (v ++ w)) ≤ 1 / (1 + t/2 * v.prod ^ 2) := by
  have hg := (gap_bounds ha ht h).1
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (block_den ha ht u v w hv h)
    (mul_nonneg ht.le hg)).trans (rem_den ha ht h hc)

theorem flip_gap (a t : ℝ) {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r) :
    remGap a t (flip rs) = remGap a t rs := by
  unfold remGap gap
  rw [forward_flip _ _ h, ← forward_flip _ _ (flip_pos h), flip_twice, mul_comm
    ((pair a t rs).2 + offset a)]

theorem lower_excursion (ha : 0 ≤ a) (ht : 0 < t) (u v w : List ℝ) (hv : v ≠ [])
    (h : ∀ r ∈ u ++ (v ++ w), 0 < r)
    (hc : ∀ r ∈ u ++ (v ++ w), a * (t * weight a r) ≤ 2 * r) :
    remGap a t (u ++ (v ++ w)) ≤ 1 / (1 + t/2 * (flip v).prod ^ 2) := by
  have hf : flip (u ++ (v ++ w)) = flip u ++ (flip v ++ flip w) := by simp [flip]
  rw [← flip_gap a t h, hf]
  apply upper_excursion ha ht _ _ _ (by simpa [flip] using hv)
  · rw [← hf]
    exact flip_pos h
  rw [← hf]
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have hp := h r hr
  have hw : a * (t * weight a (1/r)) = a * (t * weight a r) / r^2 := by
    unfold weight
    field_simp
    ring
  rw [hw, div_le_iff₀ (by positivity)]
  exact (hc r hr).trans (by field_simp; exact le_rfl)

def ceiling (rs : List ℝ) (M : ℝ) := ∀ u v : List ℝ, rs = u ++ v → u.prod ^ 2 ≤ M

theorem ceiling_one {rs : List ℝ} {M : ℝ} (hm : ceiling rs M) : 1 ≤ M := by
  simpa using hm [] rs rfl

theorem nonzero_cost_upper (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t)
    {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r) {M : ℝ} (hm : ceiling rs M) :
    (pair a t rs).1 ≤ 4 * rs.length * M := by
  induction rs generalizing M with
  | nil => simp [pair]
  | cons r rs ih =>
    have hs : ∀ s ∈ rs, 0 < s := fun s hm => h _ (List.mem_cons_of_mem _ hm)
    have hr := h r (List.mem_cons_self ..)
    have hr2 : r^2 ≤ M := by simpa using hm [r] rs rfl
    have hm1 := ceiling_one hm
    have ht' : ceiling rs (M/r^2) := by
      intro u v hu
      rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow, ← List.prod_cons]
      exact hm (r::u) v (by rw [hu]; rfl)
    have hx := nonneg ha ht hs
    have he := epos ha ht hr
    have hi := mul_le_mul_of_nonneg_left (ih hs ht') (sq_nonneg r)
    have hh : r^2 * (4 * rs.length * (M/r^2)) = 4 * rs.length * M := by field_simp
    rw [hh] at hi
    have hcost := (step_minimum a r 1 he hx).2 (Set.mem_range_self (-r))
    simp only [cost, one_pow, mul_one, neg_add_cancel, zero_pow (by decide : 2 ≠ 0),
      zero_div, add_zero] at hcost
    dsimp only [pair, List.length_cons]
    push_cast
    nlinarith only [hi, hcost, sq_nonneg (r-a), hr2, hm1, show a^2 ≤ 1 by nlinarith]

/-- Take M, N to be the two maximal squared prefix products, including the empty prefix.
Then M*N is the exponential of twice the log range. No small-noise restriction here. -/
theorem before_range (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 < t)
    {rs : List ℝ} (h : ∀ r ∈ rs, 0 < r) {M N : ℝ}
    (hm : ceiling rs M) (hn : ceiling (flip rs) N) :
    1 - remGap a t rs ≤ (4 * (rs.length : ℝ) + 1)^2 * t * (M*N) := by
  have hM := ceiling_one hm
  have hN := ceiling_one hn
  have h₁ := nonzero_cost_upper ha ha' ht h hm
  have h₂ := nonzero_cost_upper ha ha' ht (flip_pos h) hn
  have hy := nonneg ha ht (flip_pos h)
  rw [forward_flip _ _ h] at h₂ hy
  rw [show (flip rs).length = rs.length by simp [flip]] at h₂
  have hd := offset_pos ha ha'
  have hd' : offset a ≤ 1 := by unfold offset; nlinarith [sq_nonneg a]
  have hM' := zero_le_one.trans hM
  have hprod := mul_le_mul
    (show (pair a t rs).1 + offset a ≤ (4 * (rs.length : ℝ) + 1)*M by linarith)
    (show (pair a t rs).2 + offset a ≤ (4 * (rs.length : ℝ) + 1)*N by linarith)
    (by positivity) (by positivity)
  unfold remGap gap
  have hI : t * (1/t) = 1 := by field_simp
  nlinarith only [hI, mul_le_mul_of_nonneg_left hprod ht.le,
    mul_nonneg ht.le (sq_nonneg (offset a))]

assert_kernel_only upper_excursion
assert_kernel_only lower_excursion
assert_kernel_only before_range
end TetraStereo.Engine.RingSaddle.Mirror
