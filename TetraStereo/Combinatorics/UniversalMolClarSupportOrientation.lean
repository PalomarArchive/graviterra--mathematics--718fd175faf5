module

public import TetraStereo.Combinatorics.UniversalMolClarSupportProducts

@[expose] public section

/-! # Orienting all the singlets on a bipartite graph

The partner function, together with the chosen color class, determines
the sign on every compatible spin word. A different orientation changes
a product by a scalar only.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} {E : V → V → Prop} {S : Finset V}
  {i a : V} {p : V → V} {f : Spin V → ℂ} {side : V → Bool}

def Colours (E : V → V → Prop) (side : V → Bool) :=
  ∀ i a, Link E i a → side i ≠ side a

def localSign (s u : Bool) := if s then parity u else 1
def direction (s : Bool) : ℂ := if s then 1 else -1

theorem direction_sq (s : Bool) : direction s * direction s = 1 := by
  cases s <;> simp [direction]

theorem oriented {s t : Bool} (ne : s ≠ t) (u v : Bool) :
    bracket u v =
    direction s * (localSign s u * localSign t v) * (if u ≠ v then 1 else 0) := by
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp_all [bracket,direction,localSign,parity]

def signOf (side : V → Bool) (S : Finset V) (x : Spin V) :=
  ∏ j ∈ S, localSign (side j) (x j)

def canonical (side : V → Bool) (S : Finset V) (p : V → V) (x : Spin V) :=
  signOf side S x * (if Fits S p x then 1 else 0)

theorem scale_attach (i a : V) (c : ℂ) (f : Spin V → ℂ) :
    attach i a (c • f) = c • attach i a f := by
  funext x
  simp [attach,mul_left_comm]

variable [DecidableEq V]

theorem orient_step (col : Colours E side) (hi : i ∈ S) (ha : a ∈ S) (l : Link E i a)
    (p : V → V) :
    attach i a (canonical side (cut S i a) p) =
      direction (side i) • canonical side S (mend i a p) := by
  funext x
  rw [attach,oriented (col _ _ l),Pi.smul_apply,smul_eq_mul,canonical,canonical,
    fits_mend hi l.1,signOf,signOf,split_prod hi ha l.1]
  by_cases e : x i ≠ x a <;> by_cases t : Fits (cut S i a) p x <;>
    simp only [e,t,ite_true,ite_false,and_true,and_false] <;> ring

theorem Product.orient (h : Product E S f) (c : Colours E side) :
    ∃ p, Covers E S p ∧ ∃ z : ℂ, z ≠ 0 ∧ f = z • canonical side S p := by
  induction h with
  | nil =>
    refine ⟨id,fun _ k => (notMem_empty _ k).elim,1,one_ne_zero,?_⟩
    funext x
    simp [canonical,signOf,Fits]
  | @step S i a f hi ha e _ ih =>
    obtain ⟨p,hp,z,n,rfl⟩ := ih
    refine ⟨mend i a p,hp.mend hi ha e,z * direction (side i),?_,?_⟩
    · exact mul_ne_zero n (by cases side i <;> simp [direction])
    · rw [scale_attach,orient_step c hi ha e,mul_smul]

theorem Covers.canonical_mem (h : Covers E S p) (c : Colours E side) :
    canonical side S p ∈ span E S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases n : S.Nonempty
    · obtain ⟨i,hi⟩ := n
      obtain ⟨ha,e,t⟩ := h i hi
      have z := member_attach hi ha e (ih _ (cut_lt hi _) (h.delete hi rfl))
      have eq : Support.mend i (p i) p = p := by
        funext j
        by_cases ji : j = i
        · subst j
          rw [mend_first]
        by_cases ja : j = p i
        · subst j
          rw [mend_second e.1,t]
        · simp [Support.mend,ji,ja]
      rw [orient_step c hi ha e,eq] at z
      have w := Submodule.smul_mem (span E S) (direction (side i)) z
      rwa [← mul_smul,direction_sq,one_smul] at w
    · have eq := not_nonempty_iff_eq_empty.mp n
      subst S
      rw [show canonical side ∅ p = fun _ => 1 by funext x;simp [canonical,signOf,Fits]]
      exact Submodule.subset_span (Product.nil (E := E))

theorem orient_span (c : Colours E side) (S : Finset V) :
    span E S = Submodule.span ℂ {g | ∃ p, Covers E S p ∧ g = canonical side S p} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro f h
    obtain ⟨p,hp,z,_,rfl⟩ := Product.orient h c
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨p,hp,rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    exact hp.canonical_mem c

assert_kernel_only Product.orient
assert_kernel_only Covers.canonical_mem
assert_kernel_only orient_span
end
end TetraStereo.Clar.Support
