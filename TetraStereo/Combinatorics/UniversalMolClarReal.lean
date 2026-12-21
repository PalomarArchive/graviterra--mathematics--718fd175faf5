module

public import TetraStereo.Combinatorics.UniversalMolClarReadout
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-! # A real target against arbitrary complex ensembles

The proof works entirely on the three-value grid. At consecutive
nonzero points each component has the same ratio to the target.
One spare probe value per site lets us join any two nonzero points,
even when some of the binary corners vanish.
-/
namespace TetraStereo.Clar.RealTarget
open Finset MvPolynomial Function
open scoped Classical ComplexConjugate
noncomputable section

variable {ι J : Type*}
abbrev Form (ι : Type*) := (ι → ℂ) → ℂ
def OnGrid (x : ι → ℂ) := ∀ i, x i ∈ grid
def Aff (f : Form ι) := ∀ i, AffineAt f i
variable {p a : Form ι} {x y : ι → ℂ}

theorem OnGrid.change (h : OnGrid x) (i : ι) {v : ℂ} (hv : v ∈ grid) :
    OnGrid (update x i v) := by
  intro k
  by_cases hk : k = i
  · rwa [hk,update_self]
  · rw [update_of_ne hk]; exact h k

theorem zero_terms [Fintype J] (u : J → ℂ) (h : ∑ j, square (u j) = 0) :
    ∀ j, u j = 0 := by
  have h' : ∑ j, Complex.normSq (u j) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← h]
    exact sum_congr rfl fun j _ => by rw [Complex.normSq_eq_conj_mul_self,mul_comm]; rfl
  intro j
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h' j (mem_univ _))

theorem determinant [Fintype J] (u v : ℂ) (a b : J → ℂ)
    (hu : conj u = u) (hv : conj v = v)
    (la : ∑ j, square (a j) = square u) (lb : ∑ j, square (b j) = square v)
    (lab : ∑ j, square (a j + b j) = square (u + v)) :
    ∀ j, u * b j = v * a j := by
  have prod : ∑ j, square (u * b j - v * a j) = 0 := by
    calc
      _ = ∑ j, ((u*u + u*v) * square (b j) + (v*v + u*v) * square (a j) -
          u*v * square (a j + b j)) := by
        apply sum_congr rfl
        intro j _
        simp only [square,map_mul,map_add,map_sub,hu,hv]
        ring
      _ = 0 := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,la,lb,lab]
        simp only [square,map_add,hu,hv]
        ring
  exact fun j => sub_eq_zero.mp (zero_terms _ prod j)

theorem endpoint (hp : Aff p) (ha : Aff a) (x : ι → ℂ) (i : ι)
    (h : p (update x i 1) * a (update x i (-1)) =
      p (update x i (-1)) * a (update x i 1)) :
    ∀ u ∈ grid, ∀ v ∈ grid,
      p (update x i u) * a (update x i v) = p (update x i v) * a (update x i u) := by
  have pe : p (update x i 0) = (p (update x i 1) + p (update x i (-1))) / 2 := by
    rw [hp i x]; ring
  have ae : a (update x i 0) = (a (update x i 1) + a (update x i (-1))) / 2 := by
    rw [ha i x]; ring
  intro u hu v hv
  simp only [grid,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | rfl | exact h | exact h.symm |
      (rw [pe,ae]; simp only [← mul_div_assoc,mul_add,div_mul_eq_mul_div,add_mul,h])

def Adjacent (p a : Form ι) := ∀ x, OnGrid x → ∀ i, ∀ v ∈ grid,
  p x * a (update x i v) = p (update x i v) * a x

theorem adjacent [Fintype J] (A : J → Form ι) (hp : Aff p) (ha : ∀ j, Aff (A j))
    (hr : ∀ x, OnGrid x → conj (p x) = p x)
    (e : ∀ x, OnGrid x → ∑ j, square (A j x) = square (p x)) :
    ∀ j, Adjacent p (A j) := by
  intro j x hx i v hv
  have gp := hx.change i (show (1:ℂ) ∈ grid by simp [grid])
  have gm := hx.change i (show (-1:ℂ) ∈ grid by simp [grid])
  have gz := hx.change i (show (0:ℂ) ∈ grid by simp [grid])
  have s : ∑ k, square (A k (update x i 1) + A k (update x i (-1))) =
      square (p (update x i 1) + p (update x i (-1))) := by
    have scale (c : ℂ) : square (2*c) = square 2 * square c := by
      simp only [square,map_mul]; ring
    simp only [show ∀ k, A k (update x i 1) + A k (update x i (-1)) =
      2 * A k (update x i 0) from fun k => ha k i x, hp i x,scale,← mul_sum,e _ gz]
  have d := determinant _ _ (fun k => A k (update x i 1)) (fun k => A k (update x i (-1)))
    (hr _ gp) (hr _ gm) (e _ gp) (e _ gm) s j
  simpa only [update_eq_self] using endpoint hp (ha j) x i d _ (hx i) v hv


theorem spare (hp : Aff p) (hx : OnGrid x) (nx : p x ≠ 0) (i : ι) :
    (p (update x i 1) ≠ 0 ∧ p (update x i (-1)) ≠ 0) ∨
    (p (update x i 1) ≠ 0 ∧ p (update x i 0) ≠ 0) ∨
    (p (update x i (-1)) ≠ 0 ∧ p (update x i 0) ≠ 0) := by
  have e := hp i x
  have n : p (update x i (x i)) ≠ 0 := by rwa [update_eq_self]
  have h := hx i
  simp only [grid,mem_insert,mem_singleton] at h
  by_cases u : p (update x i 1) = 0
  · rw [u,zero_add] at e
    have nz : p (update x i 0) ≠ 0 := by
      intro z
      rw [z,mul_zero] at e
      rcases h with h|h|h <;> simp [h,u,e,z] at n
    exact .inr (.inr ⟨by rw [e]; exact mul_ne_zero (by norm_num) nz,nz⟩)
  by_cases v : p (update x i (-1)) = 0
  · rw [v,add_zero] at e
    exact .inr (.inl ⟨u, fun z => u (by rw [e,z,mul_zero])⟩)
  exact .inl ⟨u,v⟩

theorem common (hp : Aff p) (hx : OnGrid x) (hy : OnGrid y)
    (nx : p x ≠ 0) (ny : p y ≠ 0) (i : ι) :
    ∃ t ∈ grid, p (update x i t) ≠ 0 ∧ p (update y i t) ≠ 0 := by
  rcases spare hp hx nx i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases spare hp hy ny i with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    first | exact ⟨1, by simp [grid], by assumption, by assumption⟩
          | exact ⟨-1, by simp [grid], by assumption, by assumption⟩
          | exact ⟨0, by simp [grid], by assumption, by assumption⟩

theorem ratio (hp : Aff p) (e : Adjacent p a) (S : Finset ι)
    (hx : OnGrid x) (hy : OnGrid y) (nx : p x ≠ 0) (ny : p y ≠ 0)
    (same : ∀ j, j ∉ S → x j = y j) : a x / p x = a y / p y := by
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    rw [show x = y from funext fun i => same i (notMem_empty _)]
  | @insert i S _ ih =>
    obtain ⟨t,ht,n₁,n₂⟩ := common hp hx hy nx ny i
    have step (z : ι → ℂ) (hz : OnGrid z) (nz : p z ≠ 0) (nu : p (update z i t) ≠ 0) :
        a z / p z = a (update z i t) / p (update z i t) := by
      rw [div_eq_div_iff nz nu,mul_comm,mul_comm _ (p z)]
      exact (e z hz i t ht).symm
    rw [step x hx nx n₁, step y hy ny n₂]
    refine ih (hx.change i ht) (hy.change i ht) n₁ n₂ ?_
    intro k hk
    by_cases eq : k = i
    · rw [eq,update_self,update_self]
    · rw [update_of_ne eq,update_of_ne eq]
      exact same k (by simp [eq,hk])

/-- A pointwise statement for any grid-affine functions, without assumptions
on their values outside the measurement grid. -/
theorem grid_recovery [Fintype ι] [Fintype J] (A : J → Form ι)
    (hp : Aff p) (ha : ∀ j, Aff (A j))
    (hr : ∀ x, OnGrid x → conj (p x) = p x)
    (e : ∀ x, OnGrid x → ∑ j, square (A j x) = square (p x))
    (hx : OnGrid x) (nx : p x ≠ 0) :
    ∀ j, ∀ y, OnGrid y → A j y = (A j x / p x) * p y := by
  intro j y hy
  by_cases h : p y = 0
  · have z := e y hy
    rw [h, square,zero_mul] at z
    rw [h,mul_zero]
    exact zero_terms _ z j
  exact (div_eq_iff h).mp (ratio hp (adjacent A hp ha hr e j) univ hy hx h nx
    (fun _ he => (he (mem_univ _)).elim))

/-- Arbitrary finite complex mixtures are allowed. Weights have been
absorbed into the component amplitudes. The coefficients of the target
are real in a common phase convention. -/
theorem recovery [Fintype ι] [Fintype J] {f : Poly ι} (A : J → Poly ι)
    (tf : Thin f) (ta : ∀ j, Thin (A j)) (hr : bar f = f)
    (e : ∀ y, OnGrid y → ∑ j, square (eval y (A j)) = square (eval y f))
    (hx : OnGrid x) (nx : eval x f ≠ 0) :
    ∃ c : J → ℂ, (∀ j, A j = C (c j) * f) ∧ ∑ j, Complex.normSq (c j) = 1 := by
  have h := grid_recovery (p := fun y => eval y f) (fun j y => eval y (A j))
    (affine tf) (fun j => affine (ta j))
    (fun y hy => by rw [← evalBar (realGrid hy),hr]) e hx nx
  let c (j : J) := eval x (A j) / eval x f
  refine ⟨c, ?_, ?_⟩
  · intro j
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => grid)
    · intro i
      rw [three]
      exact lt_of_le_of_lt (degreeOf_sub_le _ _ _)
        (lt_of_le_of_lt (max_le (ta j i) ((degreeOf_C_mul_le ..).trans (tf i))) (by decide))
    · intro y hy
      rw [map_sub,map_mul,eval_C]
      exact sub_eq_zero.mpr (h j y hy)
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    have hn : square (eval x f) ≠ 0 := mul_ne_zero nx ((map_ne_zero (starRingEnd ℂ)).mpr nx)
    apply mul_right_cancel₀ hn
    rw [one_mul,Finset.sum_mul]
    refine Eq.trans ?_ (e x hx)
    apply sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_conj_mul_self, mul_comm (conj _)]
    simp only [c,square,map_div₀]
    have cn := (map_ne_zero (starRingEnd ℂ)).mpr nx
    field_simp

assert_kernel_only ratio
assert_kernel_only grid_recovery
assert_kernel_only recovery


/-- A density operator is given by a finite list of subnormalized
amplitudes whose squared norms sum to one. We only need X-positive
entries and both Z signs, without postselection or division by a
probability which could be zero. -/
def mixture {I : Type*} [Fintype I] [Fintype J] (A : J → Poly (Sites I))
    (y : Sites I → ℂ) : ℝ :=
  2 ^ (univ.filter fun i => y i = 0).card * ∑ j, Complex.normSq (eval y (A j))

theorem normalized {I : Type*} [Fintype I] [Fintype J] {f : Poly (Sites I)}
    (A : J → Poly (Sites I)) (tf : Thin f) (ta : ∀ j, Thin (A j))
    (hr : bar f = f) (unit : total f = 1)
    (e : ∀ y, OnGrid y → mixture A y = prob f [] y) :
    ∃ c : J → ℂ, (∀ j, A j = C (c j) * f) ∧ ∑ j, Complex.normSq (c j) = 1 := by
  have nf : f ≠ 0 := by
    intro hf
    simp [total,hf] at unit
  obtain ⟨z,hz⟩ := anchor_exists tf nf
  refine recovery A tf ta hr ?_ (point_grid z) hz
  intro y hy
  have eq := e y hy
  rw [mixture,prob,minus,unit,div_one] at eq
  have c := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)) eq
  have sq (v : ℂ) : (Complex.normSq v : ℂ) = square v := by
    rw [Complex.normSq_eq_conj_mul_self,mul_comm]
    rfl
  simpa only [Complex.ofReal_sum,sq] using congrArg Complex.ofReal c

assert_kernel_only normalized

end
end TetraStereo.Clar.RealTarget
