module

public import TetraStereo.Combinatorics.UniversalMolClarEarPure

@[expose] public section

/-! # A pruning rule for three different one-axis tests

Independence of the doubled columns, exact pure-state transfer,
and finiteness of every fiber can be tested before or after
removing a hexagon attached along one retained edge.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {u v : I}
  {p q : Poly (Sites I)}

def Coincide (E : I → I → Prop) :=
  ∀ p q, BondSpace E p → BondSpace E q → p ≠ 0 → q ≠ 0 →
    (BornEq p q ↔ ∀ z, prob p [] (pt z) = prob q [] (pt z))

theorem nonzero (h : Test Equal p q) (t : Thin p) (n : p ≠ 0) : q ≠ 0 := by
  obtain ⟨z,e⟩ := anchor_exists t n
  rintro rfl
  have g := h z
  unfold Equal at g
  rw [map_zero,Complex.normSq_zero] at g
  exact e (Complex.normSq_eq_zero.mp g)

theorem raw (h : Test Equal p q) (np : p ≠ 0) (tp : Thin p) (tq : Thin q)
    (r : BornEq p q) : normSq p = normSq q := by
  have m : total p = total q := sum_congr rfl fun i _ => h i
  apply (readout tp tq).mp
  intro y hy
  have g := r.grid_ratio _ hy
  rw [← m] at g
  exact square_eq.mpr ((div_left_inj₀ (total_pos tp np).ne').mp g)

theorem coincide_iff : Coincide E ↔ Transfer E := by
  constructor
  · intro k p q hp hq h
    have t := Columns.thin hp
    have b := Columns.thin hq
    by_cases e : p = 0
    · have z : q = 0 := by
        by_contra nq
        exact nonzero (p := q) (q := p) (fun i => Eq.symm (h i)) b nq e
      rw [e,z]
    apply raw h e t b
    apply (k _ _ hp hq e (nonzero h t e)).mpr
    have m : total p = total q := sum_congr rfl fun i _ => h i
    intro z
    rw [prob,prob,minus,minus,m,show Complex.normSq (eval (pt z) p) = _ from h z]
  · intro k p q hp hq np nq
    constructor
    · exact fun e z => e [] (by simp) _ (point_grid z) (by simp)
    intro e
    have t := Columns.thin hp
    have b := Columns.thin hq
    have m := total_pos t np
    have n := total_pos b nq
    let c : ℂ := Real.sqrt (total q / total p)
    have cs : Complex.normSq c = total q / total p := by
      simpa [c,Complex.normSq_apply,sq] using Real.sq_sqrt (div_pos n m).le
    have nc : c ≠ 0 := Complex.normSq_pos.mp (cs.symm ▸ div_pos n m)
    have s : Test Equal (C c * p) q := by
      intro z
      unfold Equal
      rw [map_mul,eval_C,map_mul,cs]
      have h := e z
      simp only [prob,minus,mul_div_assoc] at h
      have g := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) h
      rw [div_eq_div_iff m.ne' n.ne'] at g
      rw [div_mul_eq_mul_div,div_eq_iff m.ne',mul_comm (total q),g]
    have r := ((readout (Columns.thin (.scale c hp)) b).mpr
      (k _ _ (.scale c hp) hq s)).born (Columns.thin (.scale c hp)) b
    exact fun l hl x hx he => (scalar_born t np c nc l hl x hx he).symm.trans (r l hl x hx he)

theorem pure_fusion (uv : E u v) : Coincide (extend E u v) ↔ Coincide E := by
  rw [coincide_iff,coincide_iff,transfer_fusion uv]

theorem pruning (uv : E u v) :
    (Independent (extend E u v) ↔ Independent E) ∧
    (Coincide (extend E u v) ↔ Coincide E) ∧
    (FiniteFibers (extend E u v) ↔ FiniteFibers E) :=
  ⟨fusion uv,pure_fusion uv,finite_fusion uv⟩

assert_kernel_only coincide_iff
assert_kernel_only pruning
end
end TetraStereo.Clar.Ear
