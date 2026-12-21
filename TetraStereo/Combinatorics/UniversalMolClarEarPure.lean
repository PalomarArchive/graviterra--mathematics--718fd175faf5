module

public import TetraStereo.Combinatorics.UniversalMolClarEarFinite

@[expose] public section

/-! # Pure intensity transfer is invariant under hexagon fusion

The three restrictions determine the two squared magnitudes and
their real cross term. This argument applies when only nonlinear
pure-state transfer is known on the smaller graph.
-/
namespace TetraStereo.Clar.Ear
open Equiv Sum Columns Matching MvPolynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {u v : I}

def Equal (x y : ℂ) := Complex.normSq x = Complex.normSq y
def Transfer (E : I → I → Prop) :=
  ∀ p q, BondSpace E p → BondSpace E q → Test Equal p q → normSq p = normSq q

theorem weighted {J : Type*} (a b p q : Poly J) (ha : bar a = a) (hb : bar b = b) :
    normSq (a*p + b*q) = a^2*normSq p + b^2*normSq q +
      a*b*(normSq (p+q) - normSq p - normSq q) := by
  simp only [normSq,map_add,map_mul,ha,hb]
  ring

theorem identity {f : Poly (Sites (More I))} {p q : Poly (Sites I)}
    (s : Pieces E u v f p q) :
    normSq (joint u v * f) =
      (joint u v * short I)^2 * raiseP (normSq p) + (long u v)^2 * raiseP (normSq q) +
      (joint u v * short I) * long u v *
        (raiseP (normSq (p+q)) - raiseP (normSq p) - raiseP (normSq q)) := by
  rw [s.decomposition,weighted _ _ _ _ (by rw [map_mul,joint_bar,short_bar]) (long_bar _ _),
    ← map_add,raise_norm,raise_norm,raise_norm]

theorem transfer_fusion (uv : E u v) : Transfer (extend E u v) ↔ Transfer E := by
  constructor
  · intro h p q hp hq t
    have s : Test Equal (graft p) (graft q) :=
      graft_test t (fun c x y e => by unfold Equal at *;rw [map_mul,map_mul,e])
    have e := h _ _ (graft_mem u v hp) (graft_mem u v hq) s
    rw [graft,graft,normProd,normProd,raise_norm,raise_norm] at e
    exact raise_inj (mul_left_cancel₀ (normNe short_ne) e)
  · intro h f g hf hg t
    obtain ⟨p,q,a⟩ := decompose uv hf
    obtain ⟨r,s,b⟩ := decompose uv hg
    obtain ⟨dp,dq,ds⟩ := a.seen b t rfl
    apply mul_left_cancel₀ (normNe (joint_ne u v))
    rw [← normProd,← normProd,identity a,identity b,h p r a.p_mem b.p_mem dp,
      h q s a.q_mem b.q_mem dq,h _ _ (.add a.p_mem a.q_mem) (.add b.p_mem b.q_mem) ds]

theorem transfer_of_rank (h : Independent E) : Transfer E := by
  intro p q hp hq t
  apply inversion h (product hp hp) (product hq hq)
  intro z
  rw [map_mul,map_mul,evalBar (realGrid (point_grid z)),evalBar (realGrid (point_grid z))]
  exact square_eq.mpr (t z)

assert_kernel_only transfer_of_rank
assert_kernel_only transfer_fusion
end
end TetraStereo.Clar.Ear
