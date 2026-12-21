module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import TetraStereo.KernelOnly

@[expose] public section

/-! # The three-drawing obstruction on the 50-site patch

A drawing maps each right index to a left index. The right spin bit
is stored complemented. A common nonzero basis factor has been removed.
-/
namespace TetraStereo.Clar.Circle
open scoped ComplexConjugate
noncomputable section
abbrev Site := Fin 25
abbrev Row := Site → Site
abbrev Bits := Site → Bool

def neighbors : Site → List Site := ![[0, 1],
  [1, 2],
  [2, 3],
  [0, 4, 5],
  [1, 5, 6],
  [2, 6, 7],
  [3, 7, 8],
  [4, 9],
  [5, 9, 10],
  [6, 10, 11],
  [7, 11, 12],
  [8, 12, 13],
  [9, 14, 15],
  [10, 15, 16],
  [11, 16, 17],
  [12, 17, 18],
  [13, 18],
  [14, 19],
  [15, 19, 20],
  [16, 20, 21],
  [17, 21, 22],
  [18, 22],
  [19, 23],
  [20, 23, 24],
  [21, 24]]
def P : Row := ![0, 1, 2, 4, 6, 7, 3, 9, 5, 10, 12, 8, 14, 16, 11, 17, 13, 19, 15, 20, 22, 18, 23, 24, 21]
def invP : Row := ![0, 1, 2, 6, 3, 8, 4, 5, 11, 7, 9, 14, 10, 16, 12, 18, 13, 15, 21, 17, 19, 24, 20, 22, 23]
def Q : Row := ![1, 2, 3, 0, 5, 6, 8, 4, 10, 11, 7, 13, 9, 15, 16, 12, 18, 14, 20, 21, 17, 22, 19, 23, 24]
def invQ : Row := ![3, 0, 1, 2, 7, 4, 5, 10, 6, 12, 8, 9, 15, 11, 17, 13, 14, 20, 16, 22, 18, 19, 21, 23, 24]
def walkQ : Row := ![0, 1, 2, 6, 11, 16, 21, 20, 15, 10, 5, 4, 8, 9, 14, 13, 18, 19, 24, 23, 22, 17, 12, 7, 3]
def posQ : Row := ![0, 1, 2, 24, 11, 10, 3, 23, 12, 13, 9, 4, 22, 15, 14, 8, 5, 21, 16, 17, 7, 6, 20, 19, 18]
def R : Row := ![1, 2, 3, 0, 5, 6, 8, 4, 9, 11, 7, 13, 15, 10, 17, 12, 18, 14, 20, 16, 21, 22, 19, 23, 24]
def invR : Row := ![3, 0, 1, 2, 7, 4, 5, 10, 6, 8, 13, 9, 15, 11, 17, 12, 19, 14, 16, 22, 18, 20, 21, 23, 24]
def walkR : Row := ![0, 1, 2, 6, 11, 16, 21, 20, 24, 23, 22, 17, 12, 18, 19, 13, 9, 14, 15, 10, 5, 4, 8, 7, 3]
def posR : Row := ![0, 1, 2, 24, 21, 20, 3, 23, 22, 16, 19, 4, 12, 15, 17, 18, 5, 11, 13, 14, 7, 6, 10, 9, 8]

def Valid (p : Row) : Prop := Function.Bijective p ∧ ∀ i, p i ∈ neighbors i

theorem valid_of_inverse (p q : Row)
    (h : ∀ i, q (p i) = i ∧ p (q i) = i ∧ p i ∈ neighbors i) : Valid p := by
  exact ⟨⟨Function.LeftInverse.injective (g := q) (fun i => (h i).1),
    fun i => ⟨q i, (h i).2.1⟩⟩, fun i => (h i).2.2⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem valid : Valid P ∧ Valid Q ∧ Valid R := by
  exact ⟨valid_of_inverse P invP (by decide +kernel),
    valid_of_inverse Q invQ (by decide +kernel),
    valid_of_inverse R invR (by decide +kernel)⟩

def Fits (z w : Bits) (p : Row) := ∀ i, z (p i) = w i

theorem common {z w : Bits} {p : Row} (hp : Fits z w P) (hq : Fits z w p)
    (a b : Row) (h : (∀ i, a (b i) = i) ∧
      ∀ i : Fin 24, p (a i.castSucc) = P (a i.succ)) :
    ∀ i, w i = w (a 0) := by
  have step (i : Site) : w (a i) = w (a 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← hp, ← h.2 i, hq, ih]
  intro i
  exact (congrArg w (h.1 i)).symm.trans (step (b i))

theorem coincident {z w : Bits} (hp : Fits z w P) :
    Fits z w Q ↔ Fits z w R := by
  have flip (p : Row) (h : ∀ i, w i = w 0) : Fits z w p := by
    intro i
    obtain ⟨j, hj⟩ := valid.1.1.2 (p i)
    rw [← hj, hp, h j, h i]
  exact ⟨fun h => flip R (common hp h walkQ posQ (by decide +kernel)),
    fun h => flip Q (common hp h walkR posR (by decide +kernel))⟩

open scoped Classical in
def term (z w : Bits) (p : Row) : ℂ := if Fits z w p then 1 else 0

def amp (u : ℂ) (z w : Bits) := term z w P + u * (term z w Q - term z w R)

theorem same_data {u : ℂ} (hu : u * conj u = 1) (z w : Bits) :
    amp u z w * conj (amp u z w) = amp 1 z w * conj (amp 1 z w) := by
  by_cases h : Fits z w P
  · have hqr : term z w Q = term z w R := by
      by_cases e : Fits z w Q
      · simp [term, e, (coincident h).mp e]
      · simp [term, e, mt (coincident h).mpr e]
    simp [amp, hqr]
  · have h0 : term z w P = 0 := ite_eq_right h
    simp only [amp, h0, zero_add, map_mul, one_mul]
    rw [mul_mul_mul_comm, hu, one_mul]

def tag : Bits := fun i => decide (i = 9)

theorem anchor (u : ℂ) : amp u (fun _ => false) (fun _ => false) = 1 := by
  simp [amp, term, Fits]

theorem marker (u : ℂ) : amp u tag (tag ∘ Q) = u := by
  have hp : ¬ Fits tag (tag ∘ Q) P := fun h => by
    have ht := h 7
    exact Bool.noConfusion ht
  have hr : ¬ Fits tag (tag ∘ Q) R := fun h => by
    have ht := h 8
    exact Bool.noConfusion ht
  have hq : Fits tag (tag ∘ Q) Q := fun _ => rfl
  simp [amp, term, hp, hr, hq]

theorem distinct_rays (u v c : ℂ) (h : ∀ z w, amp u z w = c * amp v z w) :
    u = v := by
  have hc := h (fun _ => false) (fun _ => false)
  rw [anchor, anchor, mul_one] at hc
  simpa only [marker, ← hc, one_mul] using h tag (tag ∘ Q)


def weight (u : ℂ) (x : Bits × Bits) := Complex.normSq (amp u x.1 x.2)
def mass (u : ℂ) := ∑ x, weight u x
def born (u : ℂ) (x : Bits × Bits) := weight u x / mass u

private theorem total_pos {α : Type} [Fintype α] (g : α → ℂ) (a : α) (h : g a = 1) :
    0 < ∑ x, Complex.normSq (g x) := by
  apply Finset.sum_pos'
  · exact fun _ _ => Complex.normSq_nonneg _
  · exact ⟨a, Finset.mem_univ _, by simp [h]⟩

theorem mass_pos (u : ℂ) : 0 < mass u :=
  total_pos (fun x : Bits × Bits => amp u x.1 x.2) (fun _ => false, fun _ => false) (anchor u)

theorem circle :
    (Valid P ∧ Valid Q ∧ Valid R) ∧
    (∀ u : ℂ, u * conj u = 1 → born u = born 1) ∧
    (∀ u v c : ℂ, (∀ z w, amp u z w = c * amp v z w) → u = v) := by
  refine ⟨valid, ?_, distinct_rays⟩
  intro u hu
  have h : weight u = weight 1 := by
    funext x
    apply Complex.ofReal_injective
    rw [weight, weight, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, mul_comm, same_data hu, mul_comm]
  funext x
  simp only [born, mass, h]

assert_kernel_only valid
assert_kernel_only coincident
assert_kernel_only same_data
assert_kernel_only distinct_rays
assert_kernel_only mass_pos
assert_kernel_only circle
end
end TetraStereo.Clar.Circle
