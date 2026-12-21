module

public import TetraStereo.Combinatorics.UniversalMolClarSwaps
public import TetraStereo.Combinatorics.UniversalMolClarRing

@[expose] public section

/-! # A positive six-spin witness using only pair exchanges

On a consecutive triple, the sum of the three exchanges is three times
an orthogonal projection. The finite orbit calculation compares just
three images of each bit string. The positivity identity then holds
for every complex vector.
-/
namespace TetraStereo.Clar.Quantum.Ring
open Finset
open scoped Classical ComplexConjugate
noncomputable section

theorem number_inj : Function.Injective number := by
  intro x y h
  obtain ⟨n,rfl⟩ := enumerator.surjective x
  obtain ⟨m,rfl⟩ := enumerator.surjective y
  change number (bits n) = number (bits m) at h
  rw [bits_ok,bits_ok] at h
  rw [show n = m from Fin.ext h]

def s (i : Site) := exchange i (i+1)
def t (i : Site) := exchange (i+1) (i+2)
def u (i : Site) := exchange i (i+2)

def triple (i : Site) := swap i (i+1) + swap (i+1) (i+2) + swap i (i+2)
def act (i : Site) (v : State → ℂ) (x : State) := v (s i x) + v (t i x) + v (u i x)
def parent : Obs State := ∑ i, triple i
def Killed (v : State → ℂ) := ∀ i x, act i v x = 0

theorem parent_span : Span Exchanges parent := by
  have dist : ∀ i : Site, i ≠ i+1 ∧ i+1 ≠ i+2 ∧ i ≠ i+2 := by decide +kernel
  apply Span.sum
  intro i
  exact .add (.add (.atom (.inr ⟨i,i+1,(dist i).1,rfl⟩))
    (.atom (.inr ⟨i+1,i+2,(dist i).2.1,rfl⟩))) (.atom (.inr ⟨i,i+2,(dist i).2.2,rfl⟩))

def same3 (a b c d e f : State) :=
  (number a = number d ∧ number b = number e ∧ number c = number f) ∨
  (number a = number d ∧ number b = number f ∧ number c = number e) ∨
  (number a = number e ∧ number b = number d ∧ number c = number f) ∨
  (number a = number e ∧ number b = number f ∧ number c = number d) ∨
  (number a = number f ∧ number b = number d ∧ number c = number e) ∨
  (number a = number f ∧ number b = number e ∧ number c = number d)

def sameOrbit (i : Site) (x y : State) := same3 (s i x) (t i x) (u i x) (s i y) (t i y) (u i y)

theorem orbit_sum {i : Site} {x y : State} (h : sameOrbit i x y) (v : State → ℂ) :
    act i v x = act i v y := by
  simp only [sameOrbit,same3,number_inj.eq_iff] at h
  unfold act
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rw [a,b,c] <;> ring

set_option maxHeartbeats 3000000 in
theorem orbit : ∀ i : Site, ∀ x : State,
    sameOrbit i (s i x) x ∧ sameOrbit i (t i x) x ∧ sameOrbit i (u i x) x := by
  intro i
  apply on_bits
  revert i
  unfold sameOrbit same3
  decide +kernel

theorem change_sum (v w : State → ℂ) (i j : Site) (h : ∀ x, w (exchange i j x) = w x) :
    ∑ x, conj (v (exchange i j x)) * w x = ∑ x, conj (v x) * w x := by
  conv_rhs => rw [← Equiv.sum_comp (switch i j)]
  apply sum_congr rfl
  intro x _
  change _ = conj (v (exchange i j x)) * w (exchange i j x)
  rw [h]

theorem triple_eval (i : Site) (v : State → ℂ) :
    form v v (triple i) = ∑ x, conj (v x) * act i v x := by
  simp only [triple,form_add,form_swap,act,mul_add,sum_add_distrib,s,t,u]

theorem triple_pos (i : Site) (v : State → ℂ) :
    3 * (form v v (triple i)).re = ∑ x, Complex.normSq (act i v x) := by
  have sq : ∑ x, conj (act i v x) * act i v x = 3 * form v v (triple i) := by
    have expand (x) : conj (act i v x) =
        conj (v (s i x)) + conj (v (t i x)) + conj (v (u i x)) := by simp [act]
    simp only [expand,add_mul,sum_add_distrib,s,t,u]
    rw [change_sum v (act i v) i (i+1) (fun x => orbit_sum (orbit i x).1 v),
      change_sum v (act i v) (i+1) (i+2) (fun x => orbit_sum (orbit i x).2.1 v),
      change_sum v (act i v) i (i+2) (fun x => orbit_sum (orbit i x).2.2 v),triple_eval]
    ring
  have e : (∑ x, Complex.normSq (act i v x) : ℝ) = (3 * form v v (triple i)).re := by
    rw [← sq,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  rw [e,Complex.mul_re]
  norm_num

theorem parent_eval (v : State → ℂ) :
    3 * (form v v parent).re = ∑ i, ∑ x, Complex.normSq (act i v x) := by
  simp only [parent,form_sum,Complex.re_sum,mul_sum,triple_pos]

theorem parent_nonneg (v : State → ℂ) : 0 ≤ (form v v parent).re := by
  have h : 0 ≤ 3 * (form v v parent).re := by
    rw [parent_eval]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

theorem kernel_eq (v : State → ℂ) : (form v v parent).re = 0 ↔ Killed v := by
  constructor
  · intro e i x
    have h := parent_eval v
    rw [e,mul_zero] at h
    have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _)).mp h.symm i (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp z x (mem_univ _))
  · intro h
    have e := parent_eval v
    unfold Killed at h
    simp [h] at e
    exact e

assert_kernel_only orbit
assert_kernel_only parent_eval
assert_kernel_only kernel_eq
end
end TetraStereo.Clar.Quantum.Ring
