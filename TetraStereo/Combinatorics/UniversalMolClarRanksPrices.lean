module

public import TetraStereo.Combinatorics.UniversalMolClarRanksFamilies

@[expose] public section

/-! # The cost model for arbitrary finite local dimensions

An identity is free, a real symmetric letter costs two, and a purely
imaginary skew letter costs three. After restriction to two fixed
levels, an affordable product remains in the span of affordable
qubit words.
-/
namespace TetraStereo.Clar.Quantum.Ranks
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {G : J → Type*} [∀ j, Fintype (G j)]
  {H : Type*} {i n m t : ℕ}

def AllowedAt (p : ℕ) (O : Obs H) :=
  O = eye ∨ (2 ≤ p ∧ Local False O) ∨ (3 ≤ p ∧ Local True O)

def Affordable (t : ℕ) (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n) :=
  ∀ (p : J → ℕ), ∑ j, p j ≤ t → ∀ (M : ∀ j, Obs (G j)), (∀ j, AllowedAt (p j) (M j)) →
    read A (product M) = read B (product M)

def PriceTests (G : J → Type*) [∀ j, Fintype (G j)] (t : ℕ)
    (P : ∀ {i}, Ens (∀ j, G j) i → Prop) :=
  ∀ {i n : ℕ} (A : Ens (∀ j, G j) i) (B : Ens (∀ j, G j) n),
    read A eye = 1 → read B eye = 1 → P A → Affordable t A B → gram A = gram B

theorem Affordable.agrees {A : Ens (∀ j, G j) i} {B : Ens (∀ j, G j) n}
    (e : Affordable t A B) (le : 2*Fintype.card J + m ≤ t) :
    Agrees (fun S => S.card ≤ m) A B := by
  intro S keep M h
  let p (j : J) := 2 + if j ∈ S then 1 else 0
  have bound : ∑ j, p j = 2*Fintype.card J + S.card := by
    simp [p,sum_add_distrib,mul_comm]
  apply e p (bound.trans_le ((Nat.add_le_add_left keep _).trans le))
  intro j
  by_cases n : j ∈ S
  · exact .inr (.inr ⟨by simp [p,n],by simpa only [n] using h j⟩)
  exact .inr (.inl ⟨by simp [p,n],by simpa only [n] using h j⟩)

omit [Fintype J] [DecidableEq J] in
theorem include_price (f : ∀ j, Bool → G j) (inj : ∀ j, Function.Injective (f j))
    (j : J) (O : Obs (G j)) (p : ℕ) (ok : AllowedAt p O) :
    Span (fun M => ∃ a, price a ≤ p ∧ M = pauli a) (pull (includePair f j) O) := by
  rcases ok with rfl|⟨le,sym⟩|⟨le,skew⟩
  · refine .atom ⟨one,Nat.zero_le _,?_⟩
    rw [pauli_one]
    funext a b
    rw [pull,form_eye]
    simp [includePair,eye,apply_ite (starRingEnd ℂ),(inj j).eq_iff,eq_comm]
  · apply (local_span _ _ (sym.pull (include_real f j))).mono
    rintro M ⟨a,e,g⟩
    refine ⟨a,?_,g⟩
    cases a <;> simp_all [price]
  · apply (local_span _ _ (skew.pull (include_real f j))).mono
    rintro M ⟨a,e,g⟩
    exact ⟨a,by rw [e.mpr trivial];exact le,g⟩

theorem include_affordable (f : ∀ j, Bool → G j) (inj : ∀ j, Function.Injective (f j))
    {A : Ens (Spin J) i} {B : Ens (Spin J) n}
    (h : ∀ w, cost w ≤ t → table A w = table B w) :
    Affordable t (encode (product (includePair f)) A) (encode (product (includePair f)) B) := by
  intro p le M ok
  rw [compress,compress,product_pull]
  apply Span.equal (tens_span (fun j => pull (includePair f j) (M j))
    (P := fun j O => ∃ a, price a ≤ p j ∧ O = pauli a)
    (fun j => include_price f inj j (M j) _ (ok j)))
  rintro _ ⟨N,hN,rfl⟩
  choose w hw using hN
  have sub : cost w ≤ t := by
    rw [local_cost]
    exact (sum_le_sum fun j _ => (hw j).1).trans le
  have e : N = pauli ∘ w := funext fun j => (hw j).2
  rw [e]
  exact (moments A w).symm.trans ((congrArg Complex.ofReal (h w sub)).trans (moments B w))

theorem price_restrict [∀ j, Nontrivial (G j)] {P : ∀ {i}, Ens (∀ j, G j) i → Prop}
    {Q : ∀ {i}, Ens (Spin J) i → Prop} (h : PriceTests G t P)
    (embed : ∀ {i} (A : Ens (Spin J) i) (f : ∀ j, Bool → G j),
      Q A → P (encode (product (includePair f)) A)) :
    Logical (fun w => cost w ≤ t) Q := by
  choose a b n using fun j => exists_pair_ne (G j)
  let f (j : J) (v : Bool) : G j := if v then b j else a j
  have inj (j : J) : Function.Injective (f j) := by
    intro v w
    cases v <;> cases w <;> simp [f,n j,(n j).symm]
  intro i m A B u v lim e
  exact (faithful (include_ortho f inj) A B).mp (h _ _ ((include_mass f inj A).trans u)
    ((include_mass f inj B).trans v) (embed A f lim) (include_affordable f inj e))

assert_kernel_only Affordable.agrees
assert_kernel_only include_affordable
assert_kernel_only price_restrict
end
end TetraStereo.Clar.Quantum.Ranks
