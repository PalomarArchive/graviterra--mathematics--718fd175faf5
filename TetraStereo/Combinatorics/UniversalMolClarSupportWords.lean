module

public import TetraStereo.Combinatorics.UniversalMolClarAxes

@[expose] public section

/-! # Spin words, admissibility, and the collective flip equation

All functions keep the same ambient vertex set during deletion.
`Uses S f` means that the bits outside S are spectators.
No planarity or bipartition enters the definitions in this file.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section

variable {V : Type*} {S : Finset V} {E : V → V → Prop} {p : V → V}
  {i a b : V} {f g : Spin V → ℂ} {x : Spin V}

def Uses (S : Finset V) (f : Spin V → ℂ) :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

/-- Only reciprocal edges between different sites can be used. -/
def Link (E : V → V → Prop) (i a : V) := i ≠ a ∧ E i a ∧ E a i

theorem Link.symm (e : Link E i a) : Link E a i := ⟨e.1.symm,e.2.2,e.2.1⟩

def neighbours (E : V → V → Prop) (S : Finset V) (i : V) :=
  S.filter fun a => Link E i a

theorem mem_neighbours : a ∈ neighbours E S i ↔ a ∈ S ∧ Link E i a :=
  mem_filter

/-- Each nonempty finite induced subgraph has a vertex of degree at most two. -/
def TwoDegenerate (E : V → V → Prop) :=
  ∀ S : Finset V, S.Nonempty → ∃ i ∈ S, (neighbours E S i).card ≤ 2

/-- A perfect matching on S. The partner function outside S is irrelevant. -/
def Covers (E : V → V → Prop) (S : Finset V) (p : V → V) :=
  ∀ i ∈ S, p i ∈ S ∧ Link E i (p i) ∧ p (p i) = i

def Fits (S : Finset V) (p : V → V) (x : Spin V) :=
  ∀ i ∈ S, x i ≠ x (p i)

def Admissible (E : V → V → Prop) (S : Finset V) (x : Spin V) :=
  ∃ p, Covers E S p ∧ Fits S p x

def Supported (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) :=
  ∀ x, f x ≠ 0 → Admissible E S x

def parity (u : Bool) : ℂ := if u then -1 else 1

def bracket (u v : Bool) : ℂ := if u = v then 0 else parity u

@[simp] theorem bracket_self (u) : bracket u u = 0 := ite_eq_left rfl

@[simp] theorem bracket_other (u) : bracket u (!u) = parity u := by
  cases u <;> rfl

@[simp] theorem parity_sq (u) : parity u * parity u = 1 := by
  cases u <;> simp [parity]

theorem parity_cancel (u v) (h : u ≠ v) : parity u + parity v = 0 := by
  cases u <;> cases v <;> simp_all [parity]

def attach (i a : V) (f : Spin V → ℂ) : Spin V → ℂ :=
  fun x => bracket (x i) (x a) * f x

variable [DecidableEq V]

def cut (S : Finset V) (i a : V) := (S.erase i).erase a

theorem mem_cut {j : V} : j ∈ cut S i a ↔ j ≠ a ∧ j ≠ i ∧ j ∈ S := by
  simp [cut]

theorem cut_lt (hi : i ∈ S) (a : V) : cut S i a ⊂ S :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)

def flipAt (i : V) (x : Spin V) : Spin V :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_here (i : V) (x : Spin V) : flipAt i x i = !(x i) := ite_eq_left rfl
@[simp] theorem flip_away {j : V} (h : j ≠ i) (x : Spin V) :
    flipAt i x j = x j := ite_eq_right h
@[simp] theorem flip_twice (i : V) (x : Spin V) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i <;> simp [h]

def assign (i a : V) (x : Spin V) (u : Bool) : Spin V :=
  fun j => if j = i then u else if j = a then !u else x j

@[simp] theorem assign_first (i a : V) (x : Spin V) (u) :
    assign i a x u i = u := ite_eq_left rfl
@[simp] theorem assign_second (d : i ≠ a) (x : Spin V) (u) :
    assign i a x u a = !u := by simp [assign,d.symm]
@[simp] theorem assign_away {j : V} (h : j ≠ i) (k : j ≠ a) (x : Spin V) (u) :
    assign i a x u j = x j := by simp [assign,h,k]

theorem assign_eq (h : x i ≠ x a) : assign i a x (x i) = x := by
  have e : (!(x i)) = x a := by cases u : x i <;> cases v : x a <;> simp_all
  funext j
  by_cases l : j = i
  · simp [l]
  by_cases k : j = a
  · rw [assign,ite_eq_right l,ite_eq_left k,e,k]
  · exact assign_away l k _ _

theorem Uses.assign (h : Uses (cut S i a) f) (x : Spin V) (u) :
    f (assign i a x u) = f x := by
  refine h _ _ fun j hj => ?_
  obtain ⟨ja,ji,_⟩ := mem_cut.mp hj
  exact assign_away ji ja _ _

/-- Twice the total spin along X, acting on amplitudes. -/
def collective (S : Finset V) (f : Spin V → ℂ) (x : Spin V) :=
  ∑ j ∈ S, f (flipAt j x)

theorem Uses.collective (h : Uses S f) : Uses S (collective S f) := by
  intro x y e
  refine sum_congr rfl fun j _ => h _ _ fun k hk => ?_
  simp [flipAt,e k hk]

theorem split_sum (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) (v : V → ℂ) :
    ∑ j ∈ S, v j = v i + (v a + ∑ j ∈ cut S i a, v j) := by
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ (mem_erase.mpr ⟨d.symm,ha⟩)]
  rfl

theorem split_prod (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) (v : V → ℂ) :
    ∏ j ∈ S, v j = v i * (v a * ∏ j ∈ cut S i a, v j) := by
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ (mem_erase.mpr ⟨d.symm,ha⟩)]
  rfl

theorem flip_cancel (u v : Bool) :
    bracket (!u) v + bracket u (!v) = 0 := by
  cases u <;> cases v <;> simp [bracket,parity]

theorem collective_attach (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a)
    (h : Uses (cut S i a) f) :
    collective S (attach i a f) = attach i a (collective (cut S i a) f) := by
  have fi (x : Spin V) : f (flipAt i x) = f x :=
    h _ _ fun _ hk => flip_away (mem_cut.mp hk).2.1 _
  have fa (x : Spin V) : f (flipAt a x) = f x :=
    h _ _ fun _ hk => flip_away (mem_cut.mp hk).1 _
  funext x
  rw [collective,split_sum hi ha d]
  simp only [attach,flip_here,flip_away d,flip_away d.symm,fi,fa,← add_assoc,← add_mul,
    flip_cancel,zero_mul,zero_add,collective,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ja,ji,_⟩ := mem_cut.mp hj
  rw [flip_away ji.symm,flip_away ja.symm]

assert_kernel_only collective_attach
end
end TetraStereo.Clar.Support
