module

public import TetraStereo.Combinatorics.UniversalMolClarObliqueSplit

@[expose] public section

/-! # Three different ratios in one fixed local basis

The right sites use the computational basis throughout. On the left,
the two stripes use (1,1) and (1,2), together with the orthogonal row
in each case. We suppress the common positive normalization.
-/
namespace TetraStereo.Clar.Oblique
open Finset Function
open scoped Classical
noncomputable section

def slope (color : Bool) : ℂ := if color then 1 else 2

def spin (color outcome bit : Bool) : ℂ :=
  if outcome then (if bit then 1 else -slope color)
  else (if bit then slope color else 1)

theorem nz (t x y : Bool) : spin t x y ≠ 0 := by
  cases t <;> cases x <;> cases y <;> norm_num [spin,slope]

def trial (r : Bool) (k : Fin 3) : Bool × Bool :=
  if k = 0 then (r,false) else (!r, decide (k = 2))

def key (p q x r : Bool) (k : Fin 3) :=
  let l := trial r k
  spin q l.2 l.1 / (spin p x l.1 * spin q l.2 r)

theorem three (p q x r : Bool) (diff : p ≠ q) : Injective (key p q x r) := by
  have h : key p q x r 0 ≠ key p q x r 1 ∧ key p q x r 0 ≠ key p q x r 2 ∧
      key p q x r 1 ≠ key p q x r 2 := by
    cases p <;> cases q <;> cases x <;> cases r <;>
      norm_num [key,trial,spin,slope,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide] at *
  obtain ⟨a,b,c⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm a,Ne.symm b,Ne.symm c]

variable {I D : Type*} {E : I → I → Prop} {v u a b : I} {V : I → I → Prop}

def weights (c : Chart E) (z : Bits I) (i j : I) :=
  spin (Stripe.tag c j) (z (.inl j)) (z (.inr i))

theorem positive (c : Chart E) (z : Bits I) (i j) : weights c z i j ≠ 0 := nz _ _ _

theorem points (c : Chart E) (h : Corner V v u a b) (t : Stripe.tag c a ≠ Stripe.tag c b) :
    Points (weights c) v u a b 2 := by
  intro z
  let r := z (.inr u)
  let y := fun k => Sum.elim (update (fun j => z (.inl j)) b (trial r k).2)
    (update (fun i => z (.inr i)) v (trial r k).1)
  refine ⟨y,fun l i j hi hj => ?_,?_⟩
  · simp only [weights,y,Sum.elim_inl,Sum.elim_inr,update_of_ne hj,update_of_ne hi]
  have e : (fun l => value (weights c (y l)) v u a b) =
      key (Stripe.tag c a) (Stripe.tag c b) (z (.inl a)) r := by
    funext l
    simp only [value,weights,y,key,Sum.elim_inl,Sum.elim_inr,update_of_ne h.ab,
      update_of_ne (Ne.symm h.vu),update_self,r]
  rw [e]
  exact three _ _ _ _ t

theorem honeycomb [Fintype I] (c : Chart E) {m : D → I → I → ℕ}
    (r : Margins E m) (low : ∀ d i j, m d i j ≤ 2) (S : Finset D) (A : D → ℂ)
    (zero : ∀ z, ∑ d ∈ S, A d * term (weights c z) (m d) = 0) :
    ∀ d ∈ S, A d = 0 := by
  apply independent r (positive c) _ zero
  intro T big
  obtain ⟨v,u,a,b,k,j,q⟩ := corner c r big
  exact ⟨v,u,a,b,2,k,j,points c k q,fun _ _ => low _ _ _⟩

assert_kernel_only three
assert_kernel_only points
assert_kernel_only honeycomb
end
end TetraStereo.Clar.Oblique
