module

public import TetraStereo.HollowBarycentric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finite counting for the barycentric product inequalities

In the chart with vertices e_i / u and -a / u, N = 1 + sum a_i.
The inequalities in Unique are exactly the strict barycentric tests for
an integer point, cleared of denominators.
-/
namespace Hollow.Box
open Finset

def Unique (u N : ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ → ℤ, let t := 1 - (u : ℤ) * ∑ i ∈ range n, z i
    0 < t → (∀ i < n, 0 < (a i : ℤ) * t + (u : ℤ) * N * z i) →
    ∀ i < n, z i = 0

variable {u N n k : ℕ} {a : ℕ → ℕ}

theorem Unique.prefix (h : Unique u N a n) (pos : ∀ i < n, 0 < a i)
    (le : k ≤ n) : Unique u N a k := by
  intro z t ht ha
  let y := fun i => if i < k then z i else 0
  have sy : ∑ i ∈ range n, y i = ∑ i ∈ range k, z i := by
    rw [← sum_subset (range_mono le) (f := y) (by
      intro i _ ni; exact ite_eq_right (mt mem_range.mpr ni))]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have hh := h y
  simp only [sy] at hh
  have pin := hh ht (by
    intro i hi
    by_cases hp : i < k
    · rw [show y i = z i from ite_eq_left hp]; exact ha i hp
    rw [show y i = 0 from ite_eq_right hp, mul_zero, add_zero]
    exact mul_pos (Int.natCast_pos.mpr (pos i hi)) ht)
  intro i hi
  simpa [y,hi] using pin i (lt_of_lt_of_le hi le)

abbrev Word (a : ℕ → ℕ) (r : ℕ) := ∀ i : Fin r, Fin (a i)

def read (x : Word a n) (i : ℕ) : ℤ :=
  if hi : i < n then (x ⟨i,hi⟩).val else 0

private theorem limits (x : Word a n) (i : ℕ) (hi : i < n) :
    0 ≤ read x i ∧ read x i < a i := by
  rw [read,dite_eq_left hi]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (x ⟨i,hi⟩).isLt⟩

private def rem (m : ℕ) (h : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z % m).toNat, by
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr h); omega⟩

private theorem same {m : ℕ} {h : 0 < m} {x y : ℤ} (e : rem m h x = rem m h y) :
    x % (m : ℤ) = y % (m : ℤ) := by
  have he := congrArg Fin.val e
  simp only [rem] at he
  have := Int.emod_nonneg x (by omega : (m : ℤ) ≠ 0)
  have := Int.emod_nonneg y (by omega : (m : ℤ) ≠ 0)
  omega

private def height (m : ℕ) (x : Word a n) := (∑ i ∈ range n, read x i) / (m : ℤ)

private def code (u N D : ℕ) (hp : 0 < u*D) (hq : 0 < u*N) (x : Word a (k+1)) :
    Fin (u*D) × (Fin k → Fin (u*N)) :=
  (rem _ hp (∑ i ∈ range (k+1),read x i),fun i =>
    rem _ hq (read x i + (u : ℤ) * a i * height (u*D) x))


private theorem collision {D : ℕ} (hp : 0 < u * D) (hq : 0 < u * N)
    (total : D + ∑ i ∈ range (k+1), a i = N)
    {x y : Word a (k+1)} (e : code u N D hp hq x = code u N D hp hq y) :
    ∃ z : ℕ → ℤ, (∑ i ∈ range (k+1), z i) = height (u*D) x - height (u*D) y ∧
      ∀ i < k+1, (u : ℤ) * N * z i = read x i - read y i +
        (u : ℤ) * a i * (height (u*D) x - height (u*D) y) := by
  let d := height (u*D) x - height (u*D) y
  let w := fun i => read x i - read y i + (u : ℤ) * a i * d
  have s : ∑ i ∈ range (k+1), (read x i - read y i) = (u : ℤ) * D * d := by
    rw [sum_sub_distrib,← Nat.cast_mul]
    have eq := same (h := hp) (congrArg Prod.fst e)
    have hx := Int.emod_add_mul_ediv (∑ i ∈ range (k+1),read x i) ((u*D : ℕ) : ℤ)
    have hy := Int.emod_add_mul_ediv (∑ i ∈ range (k+1),read y i) ((u*D : ℕ) : ℤ)
    unfold d height
    rw [mul_sub]
    omega
  have mass : ∑ i ∈ range (k+1), w i = (u : ℤ) * N * d := by
    dsimp only [w]
    rw [sum_add_distrib,s,← sum_mul,← mul_sum,← Nat.cast_sum,← total,Nat.cast_add]
    ring
  have first (i : ℕ) (hi : i < k) : (u : ℤ)*N ∣ w i := by
    have eq := same (h := hq) (congrFun (congrArg Prod.snd e) ⟨i,hi⟩)
    have t := Int.modEq_iff_dvd.mp (Int.ModEq.symm eq)
    rw [Nat.cast_mul] at t
    unfold w d
    convert t using 1
    ring
  have all (i : ℕ) (hi : i < k+1) : (u : ℤ)*N ∣ w i := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact first i h
    rw [sum_range_succ] at mass
    rw [show w i = (u : ℤ)*N*d - ∑ j ∈ range i,w j by omega]
    exact dvd_sub (dvd_mul_right _ _) (dvd_sum (fun j hj => first j (mem_range.mp hj)))
  let z := fun i => w i / ((u : ℤ)*N)
  have ez (i : ℕ) (hi : i < k+1) : (u : ℤ)*N*z i = w i := Int.mul_ediv_cancel' (all i hi)
  refine ⟨z,?_,ez⟩
  apply mul_left_cancel₀ (show (u : ℤ)*N ≠ 0 by exact_mod_cast hq.ne')
  rw [mul_sum,← mass]
  exact sum_congr rfl fun i hi => ez i (mem_range.mp hi)

private theorem inj {D : ℕ} (hp : 0 < u * D) (hq : 0 < u * N)
    (total : D + ∑ i ∈ range (k+1), a i = N) (h : Unique u N a (k+1)) :
    Function.Injective (code (a := a) (k := k) u N D hp hq) := by
  have aux {x y : Word a (k+1)} (e : code u N D hp hq x = code u N D hp hq y)
      (le : height (u*D) x ≤ height (u*D) y) : x = y := by
    obtain ⟨z,sz,ez⟩ := collision hp hq total e
    have pin : ∀ i < k+1, z i = 0 := by
      apply h z
      · rw [sz]
        have nonpos := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg u) (sub_nonpos.mpr le)
        omega
      · intro i hi
        rw [sz,ez i hi]
        have p := (limits x i hi).1
        have q := (limits y i hi).2
        linarith only [p,q]
    have zero : ∑ i ∈ range (k+1), z i = 0 := sum_eq_zero fun i hi => pin i (mem_range.mp hi)
    funext i
    have c := ez i i.isLt
    rw [pin i i.isLt,← sz,zero,mul_zero,mul_zero,add_zero] at c
    simp only [read,dite_eq_left i.isLt] at c
    exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp c.symm))
  intro x y eq
  rcases le_total (height (u*D) x) (height (u*D) y) with le|le
  · exact aux eq le
  · exact (aux eq.symm le).symm

theorem packing {D : ℕ} (hu : 0 < u) (hd : 0 < D)
    (total : D + ∑ i ∈ range (k+1), a i = N) (h : Unique u N a (k+1)) :
    ∏ i ∈ range (k+1), a i ≤ u*D * (u*N)^k := by
  have v := Fintype.card_le_of_injective _
    (inj (Nat.mul_pos hu hd) (Nat.mul_pos hu (by omega : 0 < N)) total h)
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi,Fintype.card_fin] at v
  rw [← Fin.prod_univ_eq_prod_range]
  exact v


private theorem tail_eq (hn : 0 < N) (total : 1 + ∑ i ∈ range n, a i ≤ N) (le : k ≤ n) :
    0 < N - ∑ i ∈ range k, a i ∧
    Bary.tail (fun i => (a i : ℝ)/N) k = ((N - ∑ i ∈ range k, a i : ℕ) : ℝ)/N := by
  have lk := sum_le_sum_of_subset (f := a) (range_mono le)
  have lt : ∑ i ∈ range k, a i < N := by omega
  refine ⟨by omega,?_⟩
  unfold Bary.tail
  rw [Nat.cast_sub lt.le,Nat.cast_sum,sub_div,div_self (by positivity : (N : ℝ) ≠ 0)]
  simp only [div_eq_mul_inv, sum_mul]

theorem admissible (hu : 0 < u) (pos : ∀ i < n, 0 < a i)
    (sorted : ∀ i, i+1 < n → a (i+1) ≤ a i)
    (total : 1 + ∑ i ∈ range n, a i ≤ N) (h : Unique u N a n) :
    Bary.Admissible u (fun i => (a i : ℝ)/N) n := by
  have hn : 0 < N := by omega
  refine ⟨hu,fun i hi => div_pos (by exact_mod_cast pos i hi) (by positivity),
    fun i hi => div_le_div_of_nonneg_right (by exact_mod_cast sorted i hi) (by positivity),?_⟩
  intro r le
  cases r with
  | zero => simp [Bary.prod,Bary.tail]
  | succ j =>
    obtain ⟨hd,eq⟩ := tail_eq hn total le
    let D := N - ∑ i ∈ range (j+1), a i
    have p := packing hu hd (by omega) (h.prefix pos le)
    have q : (∏ i ∈ range (j+1), (a i : ℝ)) ≤ (u : ℝ) * D * (u * (N : ℝ))^j := by
      exact_mod_cast p
    rw [eq]
    unfold Bary.prod
    simp only [div_div,prod_div_distrib,prod_const,card_range]
    change _ ≤ (D : ℝ) / N
    rw [mul_comm (N : ℝ),pow_succ,le_div_iff₀ (by positivity)]
    field_simp
    simpa only [mul_right_comm (u : ℝ) (D : ℝ)] using q

/-- The denominator of the distinguished barycentric coordinate cannot
exceed the Sylvester value. At equality every numerator is prescribed.
The distinguished coordinate does not have to be assumed smallest. -/
theorem rigidity (hu : 0 < u) (pos : ∀ i < n, 0 < a i)
    (sorted : ∀ i, i+1 < n → a (i+1) ≤ a i)
    (total : 1 + ∑ i ∈ range n, a i = N) (h : Unique u N a n) :
    u * N ≤ f u n ∧
    (u * N = f u n → ∀ i < n, a i * (f u i + 1) = f u n) := by
  have hn : 0 < N := by omega
  have hf : 0 < f u n := by
    suffices ∀ k, 0 < f u k from this n
    intro k
    induction k with
    | zero => exact hu
    | succ i ih => exact Nat.mul_pos ih (by omega : 0 < f u i + 1)
  have endmass := (tail_eq hn total.le le_rfl).2
  rw [show N - ∑ i ∈ range n, a i = 1 by omega, Nat.cast_one] at endmass
  obtain ⟨le,stable⟩ := Bary.sharp (admissible hu pos sorted total.le h)
  unfold Bary.tail at endmass
  rw [endmass] at le stable
  constructor
  · field_simp at le
    exact_mod_cast le
  intro eq
  have ratio : (1 : ℝ)/N = (u : ℝ)/f u n := by
    rw [← eq,Nat.cast_mul]
    field_simp
  intro i hi
  have entry := stable ratio i hi
  field_simp at entry
  rw [← eq,Nat.mul_comm u N]
  exact_mod_cast entry

end Hollow.Box

assert_kernel_only Hollow.Box.Unique.prefix
assert_kernel_only Hollow.Box.packing
assert_kernel_only Hollow.Box.admissible
assert_kernel_only Hollow.Box.rigidity
#print axioms Hollow.Box.rigidity
