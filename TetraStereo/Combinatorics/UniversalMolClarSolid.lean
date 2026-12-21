module

public import TetraStereo.Combinatorics.UniversalMolClarSwitches
public import TetraStereo.Combinatorics.UniversalMolClarLaw

@[expose] public section

/-! # The Clar law for solid hexagonal patches

The only inputs to the general result are the coordinate disk and
the existence of a perfect matching. All matching, optimization
and readout inequalities are proved in this dependency closure.
-/
namespace TetraStereo.Clar.Hex
open Finset _root_.TetraStereo.Clar.Dual Equiv
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {a : Chart E}
    {B : Finset Point} {P Q : Perm I} {m : Edge E → ℕ} {n : ℕ}

/-- A single balanced flow has the same cost for every reference drawing. -/
theorem invariant (G : Solid a B) (hp : Allowed E P) (hq : Allowed E Q)
    (bal : Balanced (net a B) m) : mass m (price P) = mass m (price Q) := by
  obtain ⟨u,_,inc⟩ := integrate G (show Regular (fun e => price P e - price Q e) 0 from
    (priced hp).sub (priced hq))
  have h := bal u
  simpa only [mass,inc,mul_sub,sum_sub_distrib,sub_eq_zero] using h

/-- Any integral covering circulation dominates every alternating packing. -/
theorem upper (G : Solid a B) (hp : Allowed E P)
    (bal : Balanced (net a B) m) (met : Covers (net a B) m)
    (p : Pack E n) : (n : ℤ) ≤ mass m (price P) := by
  obtain ⟨T,Q,W⟩ := switches p
  obtain ⟨x,h,diff⟩ := potentials G W
  rw [invariant G hp W.base bal]
  simpa only [Fintype.card_fin] using packing_le_cost h (nonneg T)
    (escape G) (calibrated G W.base) (area G W diff) bal met

/-- Produce a primal sextet witness, a dual price certificate and
a maximum valid against all packings, from any one perfect matching. -/
theorem minimax (G : Solid a B) (hp : Allowed E P) :
    ∃ k, ClarNumber E k ∧ (∀ n, Pack E n → n ≤ k) ∧
      ∃ m : Edge E → ℕ, Balanced (net a B) m ∧ Covers (net a B) m ∧
        ∀ Q : Perm I, Allowed E Q → mass m (price Q) = (k : ℤ) := by
  obtain ⟨z,hz⟩ := maximize (net a B) (price P) (nonneg P) (fun _ v => bounded G hp v)
  obtain ⟨m,bal,cov,eq⟩ := circulation hz
  obtain ⟨k,lo,val⟩ := sextets G hp hz.1
  have cap (n : ℕ) (p : Pack E n) : n ≤ k := by
    have le := upper G hp bal cov p
    omega
  exact ⟨k,⟨lo,fun n h => cap n h.pack⟩,cap,m,bal,cov,
    fun Q hq => (invariant G hq hp bal).trans (eq.trans val)⟩

theorem sextet_bound (G : Solid a B) : SextetBound E := by
  intro n p
  obtain ⟨P,_,hp,_,_⟩ := id p
  obtain ⟨k,cl,hi,_⟩ := minimax G hp
  exact ⟨k,cl.1,hi n p⟩

theorem packing_iff (G : Solid a B) :
    ClarNumber E n ↔ Pack E n ∧ ∀ k, Pack E k → k ≤ n := by
  constructor
  · intro c
    refine ⟨c.1.pack,fun k p => ?_⟩
    obtain ⟨j,s,le⟩ := sextet_bound G k p
    exact le.trans (c.2 j s)
  · rintro ⟨p,hi⟩
    obtain ⟨k,s,le⟩ := sextet_bound G n p
    exact ⟨(Nat.le_antisymm (hi k s.pack) le) ▸ s,fun j t => hi j t.pack⟩

/-- No external forcing-number or Clar-number theorem is required. -/
theorem solid_law [Nonempty I] (G : Solid a B) (cl : ClarNumber E n) :
    Sharp E n := clar_law a (sextet_bound G) cl

/-- Existence of the common graph optimum and orthogonal attainment of
the exact pure-state ambiguity, starting just from a disk and a drawing. -/
theorem readout [Nonempty I] (G : Solid a B) (hp : Allowed E P) :
    ∃ k, ClarNumber E k ∧ (Pack E k ∧ ∀ n, Pack E n → n ≤ k) ∧ Sharp E k := by
  obtain ⟨k,cl,hi,_⟩ := minimax G hp
  exact ⟨k,cl,⟨cl.1.pack,hi⟩,sharp a cl.1.pack hi⟩

assert_kernel_only invariant
assert_kernel_only upper
assert_kernel_only minimax
assert_kernel_only sextet_bound
assert_kernel_only packing_iff
assert_kernel_only solid_law
assert_kernel_only readout
end
end TetraStereo.Clar.Hex
