module

public import TetraStereo.Combinatorics.UniversalMolClarIntegrate

@[expose] public section

/-! # Boundary correction and the cost of an interior circulation

The array 3P−1 is balanced at all cubic vertices. Transport the
remaining signed charges along the boundary. This gives an integral
height whose differences equal 3P−1 on every internal edge.
-/
namespace TetraStereo.Clar.Hex
open Finset _root_.TetraStereo.Clar.Dual Equiv
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}

def spike (v w : I ⊕ I) : ℤ := if w = v then 1 else 0
def inc (e : Edge E) (v : I ⊕ I) := spike (.inl (L e)) v - spike (.inr (R e)) v
def Inner (D : Net (Edge E) (Face B)) (e : Edge E) :=
  D.s e ≠ none ∧ D.t e ≠ none

variable [Fintype I]
def divg (z : Edge E → ℤ) (v : I ⊕ I) := ∑ e, z e * inc e v

theorem divg_sum (z : Edge E → ℤ) : ∑ v, divg z v = 0 := by
  unfold divg
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  simp [inc,spike,sum_sub_distrib]

theorem divg_L (z : Edge E → ℤ) (l : I) : divg z (.inl l) = line L z l := by
  apply sum_congr rfl
  intro e _
  simp [inc,spike,eq_comm]

theorem divg_R (z : Edge E → ℤ) (r : I) : divg z (.inr r) = -line R z r := by
  rw [line,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp [inc,spike,eq_comm]

theorem divg_sub (z w : Edge E → ℤ) (v : I ⊕ I) :
    divg (fun e => z e - w e) v = divg z v - divg w v := by
  simp only [divg,sub_mul,sum_sub_distrib]

theorem divg_regular {z : Edge E → ℤ} (h : ∀ v, divg z v = 0) : Regular z 0 := by
  constructor
  · intro i
    simpa only [divg_R,neg_eq_zero] using h (.inr i)
  · intro i; rw [← divg_L,h]

theorem route {D : Net (Edge E) (Face B)} {u v : I ⊕ I}
    (h : Relation.EqvGen (Rim D) u v) :
    ∃ z : Edge E → ℤ, (∀ e, Inner D e → z e = 0) ∧
      ∀ w, divg z w = spike u w - spike v w := by
  induction h with
  | rel u v edge =>
    obtain ⟨a,b,rfl,rfl⟩ := edge
    refine ⟨fun e => if e = a then 1 else 0,?_,?_⟩
    · intro e he
      exact ite_eq_right fun eq => by
        subst e
        exact b.elim he.1 he.2
    · intro w
      simp [divg,ite_mul,inc]
  | refl u => exact ⟨fun _ => 0,fun _ _ => rfl,by simp [divg]⟩
  | symm u v _ ih =>
    obtain ⟨z,hz,eq⟩ := ih
    refine ⟨fun e => 0 - z e,fun e he => by simp [hz e he],?_⟩
    intro w
    rw [divg_sub,eq,show divg (fun _ : Edge E => 0) w = 0 by simp [divg]]
    ring
  | trans u v w _ _ ih₁ ih₂ =>
    obtain ⟨z,hz,eq⟩ := ih₁
    obtain ⟨y,hy,ey⟩ := ih₂
    refine ⟨fun e => z e + y e,fun e he => by simp [hz e he,hy e he],?_⟩
    intro b
    have d : divg (fun e => z e + y e) b = divg z b + divg y b := by
      simp only [divg,add_mul,sum_add_distrib]
    rw [d,eq,ey]
    ring

theorem correct (G : Solid a B) (z : Edge E → ℤ)
    (h : ∀ v, deg E v = 3 → divg z v = 0) :
    ∃ w : Edge E → ℤ, Regular w 0 ∧ ∀ e, Inner (net a B) e → w e = z e := by
  by_cases ex : ∃ u, deg E u ≠ 3
  · obtain ⟨u,hu⟩ := ex
    have flow (v : I ⊕ I) :
        ∃ y : Edge E → ℤ, (∀ e, Inner (net a B) e → y e = 0) ∧
          ∀ w, divg y w = divg z v * (spike v w - spike u w) := by
      by_cases d : deg E v = 3
      · exact ⟨fun _ => 0,fun _ _ => rfl,by intro w; rw [h v d,zero_mul]; simp [divg]⟩
      obtain ⟨y,hy,dy⟩ := route (G.boundary v u d hu)
      refine ⟨fun e => divg z v * y e,fun e he => by simp [hy e he],?_⟩
      intro w
      rw [← dy]
      simp only [divg,Finset.mul_sum,mul_assoc]
    choose y edge charges using flow
    let adjust (e : Edge E) := ∑ v, y v e
    have all (w : I ⊕ I) : divg adjust w = divg z w := by
      have t : divg adjust w = ∑ v, divg (y v) w := by
        simp only [divg,adjust,Finset.sum_mul]
        rw [sum_comm]
      rw [t]
      simp only [charges,mul_sub,sum_sub_distrib,← sum_mul,divg_sum,zero_mul,sub_zero]
      simp [spike]
    refine ⟨fun e => z e - adjust e,divg_regular ?_,?_⟩
    · intro w
      rw [divg_sub,all,sub_self]
    · intro e he
      dsimp only
      rw [show adjust e = 0 from sum_eq_zero fun v _ => edge v e he,sub_zero]
  · push Not at ex
    exact ⟨z,divg_regular fun v => h v (ex v),fun _ _ => rfl⟩

theorem cubic {P : Perm I} (hp : Allowed E P) (v : I ⊕ I) (d : deg E v = 3) :
    divg (fun e : Edge E => 3 * price P e - 1) v = 0 := by
  have lam (s : Edge E → I) (i : I) :
      line s (fun e => 3 * price P e - 1) i =
      3 * line s (price P) i - ((univ.filter fun e => s e = i).card : ℤ) := by
    rw [line_sub,line,line,line,← sum_boole,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun e _ => by split <;> simp
  cases v with
  | inl l =>
    rw [divg_L,lam,(priced hp).2]
    simp [deg,star,show ∀ j, l = j ↔ j = l from fun _ => eq_comm] at d
    rw [d]; decide
  | inr r =>
    rw [divg_R,lam,(priced hp).1]
    simp [deg,star,show ∀ i, r = i ↔ i = r from fun _ => eq_comm] at d
    rw [d]; decide

theorem calibrated (G : Solid a B) {P : Perm I} (hp : Allowed E P) :
    Calibrated (net a B) (price P) := by
  obtain ⟨w,hw,keep⟩ := correct G _ (cubic hp)
  obtain ⟨u,_,du⟩ := integrate G hw
  refine ⟨u, fun e he ht => ?_⟩
  rw [du,keep e ⟨he,ht⟩]
  ring

assert_kernel_only route
assert_kernel_only correct
assert_kernel_only calibrated
end
end TetraStereo.Clar.Hex
