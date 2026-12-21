module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenSplit

@[expose] public section

/-! # A multiplicative transfer law for the two real quadratures -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ} (l : Layout I J n)
  {F : Sites I → Bool → Bra} {C : Sites I → Tri}

def profile (F : Site → Bool → Bra) (b : Bool) :=
  ∑ z, quadrature b (Affinity.cross F z)

def Calibrated (F : Site → Bool → Bra) : Prop :=
  ∀ z, Affinity.Regular (binaryBase true) (block F false z) (block F true z)

def Layout.localCalibration (F : Sites I → Bool → Bra) : Prop :=
  ∀ k, Calibrated ((l.groups (gauge F)).1 k)

def Layout.signalAt (F : Sites I → Bool → Bra) (z) :=
  conj (observed F (l.branch false) z) * observed F (l.branch true) z

theorem Layout.calibrated (h : l.localCalibration F) (z : Bits I) :
    Affinity.Regular (binaryBase true^n)
      (observed F (l.branch false) z) (observed F (l.branch true) z) := by
  have d (b) := l.factor (gauge F) z b
  simp only [gauge_gauge] at d
  have p := Affinity.Regular.prod univ (fun k => h k ((l.groups z).1 k))
  rw [prod_const,card_univ,Fintype.card_fin] at p
  rw [d,d]
  simpa only [mul_one] using p.product (Affinity.Regular.self
    (∏ j, residue ((l.groups (gauge F)).2 j) ((l.groups z).2 j)))

theorem Layout.signed (h : l.localCalibration F) (z : Bits I) (b : Bool) :
    quadrature b (l.signalAt F z) =
      (∏ k, quadrature b (Affinity.cross ((l.groups (gauge F)).1 k) ((l.groups z).1 k))) *
      (∏ j, ‖residue ((l.groups (gauge F)).2 j) ((l.groups z).2 j)‖^2) := by
  let R := ∏ j, residue ((l.groups (gauge F)).2 j) ((l.groups z).2 j)
  have d (w) := l.factor (gauge F) z w
  simp only [gauge_gauge] at d
  have e : l.signalAt F z =
      (∏ k, Affinity.cross ((l.groups (gauge F)).1 k) ((l.groups z).1 k)) * (conj R * R) := by
    rw [Layout.signalAt,d,d,map_mul,map_prod,mul_mul_mul_comm,←prod_mul_distrib]
    rfl
  have k := Affinity.Regular.prod univ (fun i => h i ((l.groups z).1 i))
  have v := k.phase
  rw [map_prod,←prod_mul_distrib] at v
  rw [e]
  unfold Affinity.cross
  rw [Straight.quadrature_mul b v (Affinity.Regular.self R).phase,
    Straight.quadrature_prod _ _ (fun i => (h i ((l.groups z).1 i)).phase),quadrature_self]
  simp [R,norm_prod,prod_pow]

theorem Layout.profile (f : ∀ i, Frame (F i)) (h : l.localCalibration F) (b : Bool) :
    (∑ z, quadrature b (l.signalAt F z)) =
      ∏ k, Hidden.profile ((l.groups (gauge F)).1 k) b := by
  let U j z := ‖residue ((l.groups (gauge F)).2 j) z‖^2
  have e (j) : ∑ z, U j z = 1 := by
    simpa only [U,sq] using residue_total (l.tail_frame (gauge_frame f) j)
  have m := l.total (fun k z => quadrature b (Affinity.cross ((l.groups (gauge F)).1 k) z)) U
  simp only [e,prod_const_one,mul_one] at m
  exact (sum_congr rfl (fun z _ => l.signed h z b)).trans m

assert_kernel_only Layout.calibrated
assert_kernel_only Layout.profile

end
end TetraStereo.Clar.Hidden
