module

public import TetraStereo.Combinatorics.UniversalMolClarPauli

@[expose] public section

/-! # Transport of a sharp moment threshold through independent blocks

A local cost certificate has two directions. The construction of
representatives suffices for recovery. The converse filtration on every
physical word is needed for indistinguishability below threshold.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical
noncomputable section

variable {J U : Type*} [Fintype J] [Fintype U] [DecidableEq J] [DecidableEq U]
  {r s k t : ℕ}

abbrev Blocks (J U : Type*) := J → Spin U
abbrev Tests (J U : Type*) := J → Word U
def total (w : Tests J U) := ∑ j, weight (w j)
def measure (w : Tests J U) := tens (matrix ∘ w)
def Through (t : ℕ) (A : Ens (Blocks J U) r) (B : Ens (Blocks J U) s) :=
  ∀ w : Tests J U, total w ≤ t → read A (measure w) = read B (measure w)

def ZWord (w : Word U) := ∀ i, w i = one ∨ w i = Z
def RealWord (a : Word J) := ∀ j, a j ≠ Y

def Cheap (V : Code Bool (Spin U)) :=
  ∀ w : Word U, Span (fun O => ∃ a, price a ≤ weight w ∧ O = pauli a) (pull V (matrix w))

def Reach (V : Code Bool (Spin U)) :=
  ∀ a : Letter, Span (fun O => ∃ w, weight w ≤ price a ∧ O = pull V (matrix w)) (pauli a)

def ReachZ (V : Code Bool (Spin U)) :=
  ∀ a : Letter, a ≠ Y →
    Span (fun O => ∃ w, ZWord w ∧ weight w ≤ price a ∧ O = pull V (matrix w)) (pauli a)

omit [DecidableEq U] in
@[simp] theorem zero_weight : weight (fun _ : U => one) = 0 := by simp [weight]
omit [DecidableEq J] [DecidableEq U] in
@[simp] theorem zero_measure : measure (fun _ : J => fun _ : U => one) = eye := by
  simp [measure,Function.comp_def,tens_eye]
omit [DecidableEq J] [DecidableEq U] in
@[simp] theorem zero_total : total (fun _ : J => fun _ : U => one) = 0 := by simp [total]

variable {V : Code Bool (Spin U)}
  {A : Ens (Spin J) r} {B : Ens (Spin J) s}

theorem reach_word (a : Word J) (P : Word U → Prop)
    (h : ∀ j, Span (fun O => ∃ w, P w ∧ weight w ≤ price (a j) ∧ O = pull V (matrix w))
      (pauli (a j)))
    (eq : ∀ w : Tests J U, (∀ j, P (w j)) → total w ≤ cost a →
      read (encode (power J V) A) (measure w) = read (encode (power J V) B) (measure w)) :
    table A a = table B a := by
  apply Complex.ofReal_injective
  rw [moments,moments]
  apply Span.equal (tens_span (pauli ∘ a) (P := fun j O =>
    ∃ w, P w ∧ weight w ≤ price (a j) ∧ O = pull V (matrix w)) h)
  rintro _ ⟨M,hM,rfl⟩
  choose w hw using hM
  have budget : total w ≤ cost a := by
    rw [local_cost]
    exact sum_le_sum fun j _ => (hw j).2.1
  have e := eq w (fun j => (hw j).1) budget
  have em : M = fun j => pull V (matrix (w j)) := funext fun j => (hw j).2.2
  rw [em]
  simp only [compress,measure,power,pull_tens,Function.comp_apply] at e
  exact e

theorem through_iff (h : Reach V) (g : Cheap V) :
    Through t (encode (power J V) A) (encode (power J V) B) ↔
    ∀ a, cost a ≤ t → table A a = table B a := by
  constructor
  · intro eq a ha
    exact reach_word a (fun _ => True)
      (fun j => (h (a j)).mono fun _ ⟨w,hw,e⟩ => ⟨w,trivial,hw,e⟩)
      (fun w _ hw => eq w (hw.trans ha))
  · intro eq w hw
    rw [compress,compress,measure,power,pull_tens]
    apply Span.equal (tens_span _ (P := fun j O => ∃ a, price a ≤ weight (w j) ∧ O = pauli a)
      (fun j => g (w j)))
    rintro _ ⟨M,hM,rfl⟩
    choose a ha using hM
    have budget : cost a ≤ t := by
      rw [local_cost]
      exact (sum_le_sum fun j _ => (ha j).1).trans hw
    have em : M = pauli ∘ a := funext fun j => (ha j).2
    rw [em]
    exact (moments A a).symm.trans ((congrArg Complex.ofReal (eq a budget)).trans (moments B a))

theorem recover_z (h : ReachZ V)
    (eq : ∀ w : Tests J U, (∀ j, ZWord (w j)) → total w ≤ 2 * Fintype.card J →
      read (encode (power J V) A) (measure w) = read (encode (power J V) B) (measure w)) :
    ∀ a, RealWord a → table A a = table B a := by
  intro a ha
  have le : cost a ≤ 2 * Fintype.card J := by
    rw [local_cost]
    calc
      _ ≤ ∑ _ : J, 2 := by
        apply sum_le_sum
        intro j _
        have n := ha j
        cases h' : a j <;> simp_all [price]
      _ = _ := by simp [mul_comm]
  exact reach_word a ZWord (fun j => h (a j) (ha j)) (fun w hp hw => eq w hp (hw.trans le))

theorem support_upper {i : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hi : i ≤ r)
    (h : Reach V) (g : Cheap V) (D : Ens (Spin (Fin k)) i) (E : Ens (Spin (Fin k)) s)
    (eq : Through (order k r) (encode (power (Fin k) V) D) (encode (power (Fin k) V) E)) :
    gram D = gram E := by
  exact tomography.mp ((threshold k r hk hr).1 _ _ i s hi (ensemble_rank D) (ensemble_rank E)
    ((through_iff h g).mp eq))

theorem support_lower (hk : 1 ≤ k) (hr : 1 ≤ r) {c : ℂ} (o : Ortho V c)
    (h : Reach V) (g : Cheap V) :
    ∃ i ≤ r, ∃ D E : Ens (Spin (Fin k)) i,
      let A := encode (power (Fin k) V) D
      let B := encode (power (Fin k) V) E
      read A eye = 1 ∧ read B eye = 1 ∧ gram A ≠ gram B ∧
        Through (order k r - 1) A B := by
  obtain ⟨i,hi,D,E,d,e,ne,eq⟩ := (threshold k r hk hr).2
  obtain ⟨X,hx⟩ := (rank_iff _).mp d
  obtain ⟨W,hw⟩ := (rank_iff _).mp e
  subst D E
  have diff := mt (tomography.mpr ∘ (faithful (ortho_power o) X W).mp) ne
  have same : Through (order k r - 1) (encode (power (Fin k) V) X)
      (encode (power (Fin k) V) W) := by
    apply (through_iff h g).mpr
    have pos : 0 < order k r := by unfold order; omega
    exact fun w ht => eq w (by omega)
  have mass := same (fun _ => fun _ => one) (by simp)
  rw [zero_measure] at mass
  obtain ⟨b,_,bx,bw,bne⟩ := normalize_two _ _ mass diff
  refine ⟨i,hi,scale b X,scale b W,?_⟩
  dsimp only
  rw [encode_scale,encode_scale]
  refine ⟨bx,bw,bne,fun w l => ?_⟩
  rw [read_scale,read_scale,same w l]

assert_kernel_only through_iff
assert_kernel_only recover_z
assert_kernel_only support_upper
assert_kernel_only support_lower

end
end TetraStereo.Clar.Quantum
