module

public import TetraStereo.Combinatorics.UniversalMolClarTwinEast

@[expose] public section

/-! # Changing an outcome of the second basis -/
namespace TetraStereo.Clar.Twin
open Finset Oblique Columns Hex
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E}
  {S : Finset (Double E)} {v u a b : I} {d e : Double E} {g : Gate} {A : Double E → ℂ}

def rho (g : Gate) (s x : Bool) := g.W (!s) x / g.W s x

theorem rho_ne_zero (g : Gate) (s x : Bool) : rho g s x ≠ 0 :=
  div_ne_zero (g.nz _ _) (g.nz _ _)

theorem rho_ne (g : Gate) (s : Bool) {x y : Bool} (ne : x ≠ y) :
    rho g s x ≠ rho g s y := by
  cases s with
  | false => exact g.apart x y ne
  | true =>
    intro eq
    apply g.apart x y ne
    simpa [rho] using congrArg Inv.inv eq

theorem Front.ratio (k : Front c S v u a b) (g : Gate)
    (cross : Stripe.tag c b = false) (x : Bits I) (diff : x (.inr v) ≠ x (.inr u)) :
    ∃ (y : Bits I) (t q : ℂ), t ≠ 0 ∧ q ≠ 1 ∧ ∀ d ∈ S,
      raw g c y d = t * q ^ count d v b * raw g c x d := by
  let r := fun i => rho g (x (.inl b)) (x (.inr i))
  have nz : ∀ i, r i ≠ 0 := fun i => rho_ne_zero _ _ _
  let q := r v / r u
  have ne : q ≠ 1 := fun eq => rho_ne g _ diff ((div_eq_one_iff_eq (nz u)).mp eq)
  let y := toggle (fun _ => False) (· = b) x
  let R := fun i j => if j = b then (if i = v then r u else r i) else 1
  have rn (i j) : R i j ≠ 0 := by
    simp only [R]
    split_ifs <;> simp [nz]
  let B := fun j => if j = b then r u else 1
  have bn (i j : I) : (fun _ : I => (1:ℂ)) i * B j ≠ 0 := by
    simp only [B]
    split_ifs <;> simp [nz]
  have fixed (i j) (h : Changes S i j) : R i j = (fun _ : I => (1:ℂ)) i * B j := by
    by_cases t : j = b
    · subst j
      rcases k.col i h with rfl|rfl <;> simp [R,B]
    simp [R,B,t]
  obtain ⟨e,he,_⟩ := k.moves
  refine ⟨y,term R (count e),q,term_ne rn _,ne,fun d hd => ?_⟩
  have com := common balanced R (fun _ => 1) B bn fixed hd he
  rw [raw,raw,←com,←single_term v b q (count d),←term_mul,←term_mul]
  have eq : links g c y = fun i j => R i j * single v b q i j * links g c x i j := by
    funext i j
    by_cases t : j = b
    · subst j
      by_cases h : i = v
      · subst i
        simp [links,y,toggle,cross,R,single,q,mul_div_cancel₀ _ (nz u)]
        exact (div_mul_cancel₀ _ (g.nz _ _)).symm
      simp [links,y,toggle,cross,R,single,h,r,rho,g.nz]
    simp [links,y,toggle,R,single,t]
  exact congrArg (fun W => term W (count d)) eq

assert_kernel_only Front.ratio
end
end TetraStereo.Clar.Twin
