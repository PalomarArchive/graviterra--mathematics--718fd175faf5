module

public import TetraStereo.Combinatorics.UniversalMolClarPhysical

@[expose] public section

/-! # Entries of the reduced Gram matrix

A mask selects spins inside each disjoint block. The two row labels
are arbitrary on the mask and are ignored off it. Omitted spins carry
a shared summation index. This gives the partial trace in the same
Gram convention as the input density matrix.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {U J D H G : Type*} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D] {r s t : ℕ}

abbrev Mask (J U : Type*) := J → Finset U
def size (S : Mask J U) := ∑ j, (S j).card
def cut (S : Finset U) (x y : Spin U) :=
  tens (fun i => if i ∈ S then single (x i) (y i) else eye)
def units (S : Mask J U) (x y : Blocks J U) :=
  tens (fun i => cut (S i) (x i) (y i))

def agreesOff (S : Mask J U) (x y a b : Blocks J U) :=
  ∀ j i, if i ∈ S j then a j i = x j i ∧ b j i = y j i else a j i = b j i

omit [DecidableEq J] in
theorem units_entry (S : Mask J U) (x y a b : Blocks J U) :
    units S x y a b = if agreesOff S x y a b then 1 else 0 := by
  have e (j : J) (i : U) :
      (if i ∈ S j then single (x j i) (y j i) else eye) (a j i) (b j i) =
      if (if i ∈ S j then a j i = x j i ∧ b j i = y j i else a j i = b j i) then 1 else 0 := by
    by_cases hi : i ∈ S j <;> simp [hi,single,eye]
  simp only [units,cut,tens,e]
  by_cases ok : agreesOff S x y a b
  · rw [ite_eq_left ok]
    exact prod_eq_one fun j _ => prod_eq_one fun i _ => ite_eq_left (ok j i)
  · rw [ite_eq_right ok]
    unfold agreesOff at ok
    obtain ⟨j,n⟩ := not_forall.mp ok
    obtain ⟨i,h⟩ := not_forall.mp n
    exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) (ite_eq_right h))

def reduced (A : Ens (Lab J D) r) (S : Mask J Ring.Site) (T : Mask D Bool) (x y : Lab J D) :=
  ∑ a, ∑ b, if agreesOff S x.1 y.1 a.1 b.1 ∧ agreesOff T x.2 y.2 a.2 b.2 then gram A a b else 0

def Marginals (t : ℕ) (A : Ens (Lab J D) r) (B : Ens (Lab J D) s) :=
  ∀ S T, size S + size T ≤ t → reduced A S T = reduced B S T

theorem reduced_read (A : Ens (Lab J D) r) (S : Mask J Ring.Site) (T : Mask D Bool) (x y : Lab J D) :
    reduced A S T x y = read A (tensor (units S x.1 y.1) (units T x.2 y.2)) := by
  unfold reduced read pair
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [tensor,units_entry,units_entry]
  split_ifs <;> simp_all

theorem Span.bind {P Q : Obs H → Prop} {M : Obs H} (h : Span P M)
    (inc : ∀ O, P O → Span Q O) : Span Q M := by
  induction h with
  | atom a => exact inc _ a
  | zero => exact .zero
  | add _ _ x y => exact .add x y
  | smul _ _ x => exact .smul _ x

theorem tensor_span {P : Obs H → Prop} {Q : Obs G → Prop} {M : Obs H} {N : Obs G}
    (hm : Span P M) (hn : Span Q N) :
    Span (fun O => ∃ R S, P R ∧ Q S ∧ O = tensor R S) (tensor M N) := by
  induction hm with
  | atom a =>
    induction hn with
    | atom b => exact .atom ⟨_,_,a,b,rfl⟩
    | zero => rw [show tensor _ (0 : Obs G) = 0 by funext x y;simp [tensor]];exact .zero
    | add _ _ x y => rw [tensor_add];exact .add x y
    | smul _ _ x => rw [tensor_scale];exact .smul _ x
  | zero => rw [show tensor (0 : Obs H) N = 0 by funext x y;simp [tensor]];exact .zero
  | @add X Y _ _ x y =>
    rw [show tensor (X+Y) N = tensor X N + tensor Y N by funext i j;simp [tensor,add_mul]]
    exact .add x y
  | @smul X c _ x =>
    rw [show tensor (scaled c X) N = scaled c (tensor X N) by funext i j;simp [tensor,scaled,mul_assoc]]
    exact .smul c x

def PauliOn (S : Finset U) (M : Obs (Spin U)) :=
  ∃ w, (∀ i, i ∉ S → w i = one) ∧ M = matrix w

theorem cut_span (S : Finset U) (x y : Spin U) : Span (PauliOn S) (cut S x y) := by
  let P := fun i O => ∃ a : Letter, (i ∉ S → a = one) ∧ O = pauli a
  have h (i : U) : Span (P i) (if i ∈ S then single (x i) (y i) else eye) := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact (all_local _).mono fun _ ⟨a,e⟩ => ⟨a,fun he => (he hi).elim,e⟩
    · rw [ite_eq_right hi]
      exact .atom ⟨one,fun _ => rfl,pauli_one.symm⟩
  apply (tens_span _ (P := P) h).mono
  rintro _ ⟨M,hM,rfl⟩
  unfold P at hM
  choose w hw using hM
  exact ⟨w,fun i => (hw i).1,congrArg tens (show M = pauli ∘ w from funext fun i => (hw i).2)⟩

theorem units_span (S : Mask J U) (x y : Blocks J U) :
    Span (fun M => ∃ w, total w ≤ size S ∧ M = measure (U := U) (J := J) w) (units S x y) := by
  apply (tens_span _ (P := fun j => PauliOn (S j))
    (fun j => cut_span (S j) (x j) (y j))).mono
  rintro _ ⟨M,hM,rfl⟩
  unfold PauliOn at hM
  choose w hw using hM
  refine ⟨w,?_,congrArg tens (show M = matrix ∘ w from funext fun j => (hw j).2)⟩
  apply sum_le_sum
  intro j _
  apply card_le_card
  intro i hi
  exact by_contra fun e => (mem_filter.mp hi).2 ((hw j).1 i e)

def mask (w : Tests J U) : Mask J U := fun j => univ.filter fun i => w j i ≠ one

theorem single_span (A : Obs Bool) :
    Span (fun O => ∃ a b, O = single a b) A := by
  have h : A = ∑ a, ∑ b, scaled (A a b) (single a b) := by
    funext x y
    cases x <;> cases y <;> simp [Finset.sum_apply,scaled,single]
  rw [h]
  exact Span.sum _ fun a => Span.sum _ fun b => .smul _ (.atom ⟨a,b,rfl⟩)

theorem matrix_span (w : Word U) :
    Span (fun O => ∃ x y, O = cut (univ.filter fun i => w i ≠ one) x y) (matrix w) := by
  let S := univ.filter fun i => w i ≠ one
  let P := fun i O => ∃ a b : Bool, O = if i ∈ S then single a b else eye
  have h (i : U) : Span (P i) (pauli (w i)) := by
    by_cases hi : i ∈ S
    · exact (single_span _).mono fun _ ⟨a,b,e⟩ => ⟨a,b,by rw [ite_eq_left hi,e]⟩
    · have eq : w i = one := by simpa [S] using hi
      exact .atom ⟨false,false,by rw [ite_eq_right hi,eq,pauli_one]⟩
  apply (tens_span _ (P := P) h).mono
  rintro _ ⟨M,hM,rfl⟩
  unfold P at hM
  choose x y eq using hM
  exact ⟨x,y,congrArg tens (funext eq)⟩

theorem measure_span (w : Tests J U) :
    Span (fun O => ∃ x y, O = units (mask w) x y) (measure w) := by
  apply (tens_span _ (P := fun j O => ∃ x y, O = cut (mask w j) x y)
    (fun j => matrix_span (w j))).mono
  rintro _ ⟨M,hM,rfl⟩
  choose x y eq using hM
  exact ⟨x,y,congrArg tens (funext eq)⟩

theorem partial_trace {A : Ens (Lab J D) r} {B : Ens (Lab J D) s} :
    Marginals t A B ↔ Physical t A B := by
  constructor
  · intro h w u le
    apply Span.equal (tensor_span (measure_span w) (measure_span u))
    rintro _ ⟨_,_,⟨x,y,rfl⟩,⟨a,b,rfl⟩,rfl⟩
    have e := congrFun (congrFun (h (mask w) (mask u) le) (x,a)) (y,b)
    rw [reduced_read,reduced_read] at e
    exact e
  · intro h S T le
    funext x y
    rw [reduced_read,reduced_read]
    apply Span.equal (tensor_span (units_span S x.1 y.1) (units_span T x.2 y.2))
    rintro _ ⟨_,_,⟨w,hw,rfl⟩,⟨u,hu,rfl⟩,rfl⟩
    exact h w u ((Nat.add_le_add hw hu).trans le)

assert_kernel_only reduced_read
assert_kernel_only partial_trace
end
end TetraStereo.Clar.Quantum
