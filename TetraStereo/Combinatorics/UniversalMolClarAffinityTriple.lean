module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityStatistic

@[expose] public section

/-! # Cross moments of the five pair statistics at one site -/
namespace TetraStereo.Clar.Affinity
open Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F : Site → Z → Bra} {i j k : Site}

def triple (F : Site → Z → Bra) (i j k : Site) :=
  ∑ u, weight (F i u) * ∑ v, weight (F j v) * ∑ w, weight (F k w) *
    (dot F j k v w * (dot F i j u v * dot F i k u w))

theorem star_reduce (f : ∀ l, Frame (F l)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (b : Bool) :
    avg F b (fun z => radial F i j z * radial F i k z) =
      ∑ u, weight (F i u) * avg F b (fun z => dot F i j u (z j) * dot F i k u (z k)) := by
  have t (u : Z) : weight (F i u) * avg F b
      (fun z => dot F i j u (z j) * dot F i k u (z k)) =
      ∑ z, if z i = u then law F b z * (dot F i j u (z j)*dot F i k u (z k)) else 0 := by
    have h := centered_three f ij ik jk ((f i).center_indicator u)
      ((f j).center_axis j (axis i (F i u))) ((f k).center_axis k (axis i (F i u))) b
    let D (z : Site → Z) := dot F i j u (z j)*dot F i k u (z k)
    change (∑ z, law F b z * (indicator _ _ (z i) *
      dot F i j u (z j) * dot F i k u (z k))) = 0 at h
    have e (z : Site → Z) :
        law F b z * (indicator (F i) u (z i) * dot F i j u (z j)*dot F i k u (z k)) =
        (if z i = u then law F b z * D z else 0) - weight (F i u) * (law F b z * D z) := by
      unfold D indicator
      split <;> ring
    simp only [e,sum_sub_distrib,←mul_sum] at h
    exact (sub_eq_zero.mp h).symm
  simp_rw [t]
  rw [sum_comm]
  simp [avg,radial]

theorem star_avg (f : ∀ l, Frame (F l)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (b : Bool) :
    avg F b (fun z => radial F i j z * radial F i k z) = rate (adjacent j k) b * triple F i j k := by
  rw [star_reduce f ij ik jk,triple,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [avg_pair f jk b (fun v w => dot F i j u v * dot F i k u w)]
  have e (v w) : weight (F j v) * weight (F k w) *
        (1 + rate (adjacent j k) b * dot F j k v w) * (dot F i j u v * dot F i k u w) =
      weight (F j v) * dot F i j u v * (weight (F k w) * dot F i k u w) +
        rate (adjacent j k) b * (weight (F j v) * (weight (F k w) *
          (dot F j k v w * (dot F i j u v * dot F i k u w)))) := by ring
  simp only [e,sum_add_distrib,←mul_sum,centroid f,mul_zero,zero_add]
  ring

theorem star_paired (f : ∀ l, Frame (F l)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    paired F (fun z => radial F i j z * radial F i k z) =
      2 * tilt (adjacent j k) * triple F i j k := by
  rw [paired,star_avg f ij ik jk,star_avg f ij ik jk]
  cases adjacent j k <;> norm_num [tilt,rate] <;> ring

assert_kernel_only star_paired

end
end TetraStereo.Clar.Affinity
