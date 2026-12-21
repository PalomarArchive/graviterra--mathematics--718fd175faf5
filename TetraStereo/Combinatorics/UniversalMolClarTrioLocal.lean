module

public import TetraStereo.Combinatorics.UniversalMolClarTrioCert

@[expose] public section

/-! # The deficient local interpolation problem -/
namespace TetraStereo.Clar.Trio
open Finset Four
open scoped ComplexConjugate
noncomputable section

def points (p : Axis) (a u : Bool) (i : Fin 4) :=
  embed (num p i) / embed (den p a u i)

theorem clear (p : Axis) (a u : Bool) (i j : Fin 4) : embed (block p a u i j) =
    (embed (den p a u i) * conj (embed (den p a u i))) * feature (points p a u i) j := by
  have n : embed (den p a u i) ≠ 0 := by
    rw [den,mul]
    exact mul_ne_zero (nz (edges _ _ _ _)) (nz (edges _ _ _ _))
  have t : conj (embed (den p a u i)) ≠ 0 := by simp [n]
  simp only [block,mul,adj,feature,points,map_div₀]
  split_ifs <;> field_simp

theorem solve (p : Axis) (a u : Bool) (x : Fin 4 → ℂ)
    (hyp : a = u ∨ ∃ k : Fin 3, x k.castSucc = 0)
    (eq : ∀ i, ∑ j, feature (points p a u i) j * x j = 0) : x = 0 := by
  have use : ∃ k : Fin 3, a = u ∨ x k.castSucc = 0 := by
    rcases hyp with h|⟨k,h⟩
    · exact ⟨0,.inl h⟩
    exact ⟨k,.inr h⟩
  obtain ⟨k,hk⟩ := use
  apply invert _ (certificate p a u k)
  intro i
  by_cases h : a = u ∨ i ≠ 3
  · simp only [repair,ite_eq_left h,clear,mul_assoc,←mul_sum,eq,mul_zero]
  have e : x k.castSucc = 0 := hk.resolve_left (fun hu => h (.inl hu))
  rw [sum_eq_single_of_mem k.castSucc (mem_univ _),e,mul_zero]
  intro j _ ne
  have z : embed 0 = 0 := by apply Complex.ext <;> simp [embed]
  rw [repair,ite_eq_right h,ite_eq_right ne,z,zero_mul]

theorem isolate {D : Type*} {T : Finset D}
    (j : D → Fin 4) (f : D → ℂ) (r : ℂ) (hr : r ≠ 0)
    (p : Axis) (a u : Bool)
    (sep : a = u ∨ ∃ k : Fin 3, ∑ d ∈ T with k.castSucc = j d, f d = 0)
    (eq : ∀ i, ∑ d ∈ T, f d * (feature (points p a u i) (j d) /
      feature r (j d)) = 0) (t : Fin 4) : ∑ d ∈ T with t = j d, f d = 0 := by
  let y := fun k => (∑ d ∈ T with k = j d, f d) / feature r k
  have yz : y = 0 := by
    apply solve p a u
    · rcases sep with h|⟨k,h⟩
      · exact .inl h
      exact .inr ⟨k,by simp only [y,h,zero_div]⟩
    intro i
    simp only [y,sum_filter,div_eq_mul_inv,sum_mul,mul_sum]
    rw [sum_comm,←eq i]
    apply sum_congr rfl
    intro d _
    rw [sum_eq_single_of_mem (j d) (mem_univ _),ite_eq_left rfl]
    · ring
    intro k _ ne
    simp [ne,eq i]
  exact (div_eq_zero_iff.mp (show y t = 0 from congrFun yz t)).resolve_right (feature_ne hr t)

assert_kernel_only solve
assert_kernel_only isolate
end
end TetraStereo.Clar.Trio
