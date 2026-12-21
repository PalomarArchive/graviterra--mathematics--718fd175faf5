module

public import TetraStereo.Combinatorics.UniversalMolClarXYZWest

@[expose] public section

/-! # Paired toggles on consecutive varying north edges -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u t f a b : I} {s : Bool} {z : Bits I} {A : Pair E → ℂ}

def multiplier (c : Chart E) (z : Bits I) (v a t f : I) (s : Bool) :=
  coeff s (-1) (rmul c z t f * lmul c z v a)

theorem multiplier_ne : multiplier c z v a t f s ≠ 0 :=
  coeff_ne (by simp) (mul_ne_zero (nz _ _ _ _) (nz _ _ _ _)) _

theorem Below.same (h : Below c S v a t) (k : Rim c S v a b) : right c t = left c a := by
  rw [right,left,h.pos,k.base]

theorem Below.invert (h : Below c S v a t) (k : Rim c S v a b) (m : Rim c S t f a)
    (z : Bits I) : multiplier c z v a t f true = -multiplier c z v a t f false := by
  have n : left c f ≠ right c v := by
    rw [m.colored.1,h.same k,k.colored.1]
    exact (show ∀ p, Trio.tip (Trio.tip p) ≠ p by decide +kernel) _
  have r : conj (rmul c z t f * lmul c z v a) = -(rmul c z t f * lmul c z v a) := by
    rw [rmul,lmul,phase,phase,h.same k,←mul,←adj,
      consecutive _ _ _ _ _ _ _ (by rw [←h.same k];exact m.cross.symm) k.cross.symm n,neg]
  simp only [multiplier,coeff,ite_true,Bool.false_eq_true,ite_false,map_neg,map_one,r]
  ring

variable [Fintype I]

theorem Below.scales (h : Below c S v a t) (k : Rim c S v a b) (g : Covered c S)
    (z : Bits I) (s : Bool) (p : ∀ d ∈ S, Single s d v b → (layer (!s) d).val t = f) :
    Scales c S (fun d => Single s d v b) (toggle z t a) z (multiplier c z v a t f s) := by
  intro d hd q
  have sub := h.single k g hd q
  have ff := p _ hd q
  have u : f ≠ a := fun e => sub.2 (ff.trans e)
  have r : right c t ≠ left c f := by
    rw [←ff]
    exact off_axis (h.north k) sub.2
  have l := at_pair z sub.1 (h.same k)
  rw [←neg_one_mul] at l
  exact factor (d := d) (s := s) l
    (across_pair z u ff (k.occupy g hd q) r k.cross)

theorem Below.opposite (h : Below c S v a t) (k : Rim c S v a b) (g : Covered c S)
    (m : Rim c S t f a) (z : Bits I) :
    ∃ q ≠ 0, Oppose c S v b (toggle z t a) z q := by
  refine ⟨multiplier c z v a t f false,multiplier_ne,fun s => ?_⟩
  have e := h.scales k g z s (f := f) (fun _ hd p => m.occupy g hd (h.single k g hd p))
  cases s
  · exact e
  rw [h.invert k m] at e
  exact e

theorem Below.move (h : Below c S v a t) (k : Rim c S v a b) (g : Covered c S)
    (z : Bits I) (s : Bool) :
    ∃ q ≠ 0, Scales c S (fun d => Single s d v b) (toggle z t a) z q := by
  by_cases occ : ∃ d ∈ S, Single s d v b
  · obtain ⟨d,hd,p⟩ := occ
    refine ⟨multiplier c z v a t ((layer (!s) d).val t) s,multiplier_ne,h.scales k g z s ?_⟩
    intro e he r
    exact fixed_at (h.last k) (h.north k) he hd (h.single k g he r).2 (h.single k g hd p).2
  exact ⟨1,one_ne_zero,fun d hd p => (occ ⟨d,hd,p⟩).elim⟩

assert_kernel_only Below.invert
assert_kernel_only Below.opposite
assert_kernel_only Below.move
end
end TetraStereo.Clar.XYZ
