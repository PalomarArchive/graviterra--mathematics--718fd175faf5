module

public import TetraStereo.Combinatorics.UniversalMolClarSupportProducts

@[expose] public section

/-! # Physical common rotations of dimer products

For partial matchings the finite sum over all ambient strings counts
spectator bits repeatedly. The two powers of two in `Product.action`
cancel this multiplicity without dividing by any state amplitude.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section

/-- Physical singlet condition on the original site-labelled spins. -/
def Invariant {V : Type*} [Fintype V] [DecidableEq V] (f : Spin V → ℂ) :=
  ∀ U : Obs Bool, det U = 1 → Ortho U 1 → lift (power V U) f = f

def term (U : Obs Bool) (r s u v : Bool) :=
  bracket r s * (U r u * U s v)

theorem term_sum {U : Obs Bool} (h : det U = 1) (r s u v : Bool) :
    term U r s u v + term U (!r) s u v +
      (term U r (!s) u v + term U (!r) (!s) u v) = bracket u v := by
  unfold det at h
  cases r <;> cases s <;> cases u <;> cases v <;> simp [term,bracket,parity]
  all_goals first | ring1 | linear_combination h | linear_combination -h

variable {V : Type*} [DecidableEq V] [Fintype V] {E : V → V → Prop} {S : Finset V}
  {i a : V} {f : Spin V → ℂ} {U : Obs Bool}

omit [Fintype V] in
def flipEquiv (i : V) : Equiv.Perm (Spin V) where
  toFun := flipAt i
  invFun := flipAt i
  left_inv := flip_twice i
  right_inv := flip_twice i

theorem sum_flip (i : V) (f : Spin V → ℂ) :
    (∑ x, f (flipAt i x)) = ∑ x, f x := Equiv.sum_comp (flipEquiv i) f

theorem sum_four (i a : V) (g : Spin V → ℂ) :
    4 * ∑ x, g x =
      ∑ x, (g x + g (flipAt i x) + (g (flipAt a x) + g (flipAt i (flipAt a x)))) := by
  have t := sum_flip a (fun x => g (flipAt i x))
  simp only [sum_add_distrib,t,sum_flip]
  ring

omit [Fintype V] in
theorem Uses.away (h : Uses S f) (i : V) (mi : i ∉ S) (x : Spin V) :
    f (flipAt i x) = f x :=
  h _ _ fun j hj => flip_away (show j ≠ i from fun e => mi (e ▸ hj)) x

def tail (S : Finset V) (U : Obs Bool) (f : Spin V → ℂ) (y x : Spin V) :=
  f x * ∏ j ∈ S, U (x j) (y j)

omit [Fintype V] [DecidableEq V] in
theorem Uses.tail (h : Uses S f) (U : Obs Bool) (y : Spin V) :
    Uses S (tail S U f y) := by
  intro x z e
  rw [Support.tail,Support.tail,h x z e]
  exact congrArg _ (prod_congr rfl fun j hj => by rw [e j hj])

theorem pair_action (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) (u : Uses (cut S i a) f)
    (h : det U = 1) (y : Spin V) :
    4 * (∑ x, tail S U (attach i a f) y x) =
      bracket (y i) (y a) * ∑ x, tail (cut S i a) U f y x := by
  have formula (x : Spin V) : tail S U (attach i a f) y x =
      term U (x i) (x a) (y i) (y a) * tail (cut S i a) U f y x := by
    rw [tail,split_prod hi ha d,attach,term,tail]
    ring
  let g := tail (cut S i a) U f y
  have k : Uses (cut S i a) g := u.tail _ _
  have fi := k.away i (by simp [cut])
  have fa := k.away a (by simp [cut])
  rw [sum_four i a,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [formula,flip_here,flip_away d,flip_away d.symm]
  change term U (x i) (x a) (y i) (y a) * g x +
    term U (!(x i)) (x a) (y i) (y a) * g (flipAt i x) +
    (term U (x i) (!(x a)) (y i) (y a) * g (flipAt a x) +
     term U (!(x i)) (!(x a)) (y i) (y a) * g (flipAt i (flipAt a x))) = _
  rw [fi,fi,fa,← add_mul,← add_mul,← add_mul,term_sum h]

omit [Fintype V] in
theorem pair_count (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a) :
    (2 : ℂ)^S.card = 4 * 2^(cut S i a).card := by
  have m : a ∈ S.erase i := mem_erase.mpr ⟨d.symm,ha⟩
  have e : S.card = (cut S i a).card + 2 := by
    have p := card_pos.mpr ⟨a,m⟩
    rw [card_erase_of_mem hi] at p
    rw [cut,card_erase_of_mem m,card_erase_of_mem hi]
    omega
  rw [e,pow_add]
  ring

theorem Product.action (p : Product E S f) (h : det U = 1) (y : Spin V) :
    (2:ℂ)^S.card * (∑ x, tail S U f y x) = 2^Fintype.card V * f y := by
  induction p with
  | nil => simp [tail,Spin]
  | @step S i a f hi ha e g ih =>
    rw [pair_count hi ha e.1,mul_comm 4,mul_assoc,pair_action hi ha e.1 g.uses h,
      mul_left_comm,ih,attach]
    ring

theorem Product.rotation (p : Product E univ f) (h : det U = 1) :
    lift (power V U) f = f := by
  funext y
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) (two_ne_zero : (2:ℂ) ≠ 0))
  have e := p.action h y
  rw [card_univ] at e
  exact e

theorem member_rotation (p : f ∈ span E univ) (h : det U = 1) :
    lift (power V U) f = f := by
  unfold span at p
  induction p using Submodule.span_induction with
  | mem _ a => exact Product.rotation a h
  | zero => funext x;simp [lift]
  | add f g _ _ u v =>
    funext x
    rw [Pi.add_apply,← congrFun u x,← congrFun v x]
    simp [lift,add_mul,sum_add_distrib]
  | smul c f _ u =>
    funext x
    rw [Pi.smul_apply,← congrFun u x]
    simp [lift,mul_assoc,mul_sum]

theorem member_invariant (p : f ∈ span E univ) : Invariant f :=
  fun w h _ => member_rotation (U := w) p h

assert_kernel_only Product.rotation
assert_kernel_only member_invariant
end
end TetraStereo.Clar.Support
