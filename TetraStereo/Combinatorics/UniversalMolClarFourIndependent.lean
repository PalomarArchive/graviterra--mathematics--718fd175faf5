module

public import TetraStereo.Combinatorics.UniversalMolClarFourGeometry

@[expose] public section

/-! # Independence for ordered matching pairs -/
namespace TetraStereo.Clar.Four
open Finset Matching Oblique
open scoped Classical ComplexConjugate
noncomputable section

variable {I D : Type*} {T : Finset D} {x : Fin 4 → ℂ}

theorem isolate (j : D → Fin 4) (f : D → ℂ) (r : ℂ) (hr : r ≠ 0)
    (good : Separates x) (eq : ∀ i, ∑ d ∈ T, f d * (feature (x i) (j d) /
      feature r (j d)) = 0) (t : Fin 4) : ∑ d ∈ T with t = j d, f d = 0 := by
  let y := fun k => (∑ d ∈ T with k = j d, f d) / feature r k
  have yz : y = 0 := by
    apply good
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

variable [Fintype I] {E : I → I → Prop} {S : Finset (Pair E)} {v u a b : I}
  {A : Pair E → ℂ}

theorem split (c : Chart E) (k : Corner (Varies combined S) v u a b)
    (q : left c b = !left c a) (p : right c u = !right c v) (ne : S.Nonempty)
    (zero : ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0) (t : Fin 4) (z : Bits I) :
    ∑ d ∈ S with t = tag d v b, A d * ordered (edge c z) d = 0 := by
  obtain ⟨y,off,sep⟩ := tests c k.vu k.ab q p z
  apply isolate (fun d => tag d v b) _ _ (value_ne (edge_ne c z) v u a b) sep _ t
  intro i
  obtain ⟨s,ns,eq⟩ := rescale k ne (edge_ne c z) (edge_ne c (y i)) (off i)
  apply mul_left_cancel₀ ns
  rw [mul_zero,mul_sum,←zero (y i)]
  apply sum_congr rfl
  intro d hd
  rw [eq _ hd]
  ring

theorem independent (c : Chart E) (zero : ∀ z, ∑ d ∈ S, A d * ordered (edge c z) d = 0) :
    ∀ d ∈ S, A d = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d hd
    by_cases big : 1 < S.card
    · obtain ⟨v,u,a,b,k,varies,q,p⟩ := Four.corner c big
      let T := S.filter fun e => tag d v b = tag e v b
      have ss : T ⊂ S := by
        obtain ⟨m,hm,n,hn,diff⟩ := varies
        rw [combined_eq,combined_eq] at diff
        by_cases l : tag d v b = tag m v b
        · exact filter_ssubset.mpr ⟨n,hn,fun g => diff (congrArg Fin.val (l.symm.trans g))⟩
        exact filter_ssubset.mpr ⟨m,hm,l⟩
      exact ih T ss (split c k q p ⟨_,hd⟩ zero _) d (mem_filter.mpr ⟨hd,rfl⟩)
    have eq := zero (fun _ => false)
    rw [sum_eq_single_of_mem d hd] at eq
    · exact (mul_eq_zero.mp eq).resolve_right (ordered_ne (edge_ne _ _) _)
    intro e he n
    exact (big (one_lt_card.mpr ⟨e,he,d,hd,n⟩)).elim

theorem full (c : Chart E) (zero : ∀ z, ∑ d, A d * ordered (edge c z) d = 0) : A = 0 :=
  funext fun d => independent c zero d (mem_univ _)

assert_kernel_only split
assert_kernel_only independent
assert_kernel_only full
end
end TetraStereo.Clar.Four
