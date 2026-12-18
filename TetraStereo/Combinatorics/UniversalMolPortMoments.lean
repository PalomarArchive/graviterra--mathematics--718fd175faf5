module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolMirrorJointProfile
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

/-!
# Stabilizer moments on arbitrary subsets of permutation actions

Weight each group element by any rational number. Summing one more joint
test against these weights multiplies each point's contribution by the
total weight of its stabilizer. This works even when the samples are
not invariant under the group. Uniform weights give reciprocal indices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
open Joint (hits fixes hits_cons hits_nil)

variable {I G : Type} [Group G] [Fintype G] [DecidableEq I]

def freq (p : G →* Equiv.Perm I) (i : I) : ℚ :=
  ((Finset.univ.filter fun g : G => p g i = i).card : ℚ) / Fintype.card G

def mass (p : G →* Equiv.Perm I) (w : G → ℚ) (i : I) : ℚ :=
  ∑ g : G, if p g i = i then w g else 0

private theorem weight_step (p : G →* Equiv.Perm I) (s : Finset I) (w : G → ℚ) (j : ℕ) :
    ∑ i ∈ s, (mass p w i)^(j+1) =
      ∑ g : G, w g * ∑ i ∈ s.filter (fixes p g ·), (mass p w i)^j := by
  simp only [pow_succ',mass,Finset.sum_mul,ite_mul,zero_mul,Finset.sum_filter,
    Finset.mul_sum,mul_ite,mul_zero,fixes,decide_eq_true_eq]
  exact Finset.sum_comm

theorem weighted_moments (p q : G →* Equiv.Perm I) (s t : Finset I) (k : ℕ)
    (h : ∀ ws : List G, ws.length ≤ k → hits s (fixes p) ws = hits t (fixes q) ws)
    (w : G → ℚ) (j : ℕ) (hj : j ≤ k) :
    ∑ i ∈ s, (mass p w i)^j = ∑ i ∈ t, (mass q w i)^j := by
  induction j generalizing s t k with
  | zero =>
    have e := h [] (Nat.zero_le k)
    rw [hits_nil,hits_nil] at e
    simp [e]
  | succ j ih =>
    rw [weight_step,weight_step]
    refine Finset.sum_congr rfl fun g _ => congrArg (w g * ·) ?_
    apply ih _ _ j _ (le_refl j)
    intro ws hw
    rw [← hits_cons,← hits_cons]
    exact h (g :: ws) ((Nat.succ_le_succ hw).trans hj)

theorem mass_uniform (p : G →* Equiv.Perm I) (i : I) :
    mass p (fun _ => (Fintype.card G : ℚ)⁻¹) i = freq p i := by
  simp only [mass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, freq, div_eq_mul_inv]

theorem moments (p q : G →* Equiv.Perm I) (s t : Finset I) (k : ℕ)
    (h : ∀ ws : List G, ws.length ≤ k → hits s (fixes p) ws = hits t (fixes q) ws)
    (j : ℕ) (hj : j ≤ k) :
    ∑ i ∈ s, (freq p i)^j = ∑ i ∈ t, (freq q i)^j := by
  simpa only [mass_uniform] using
    weighted_moments p q s t k h (fun _ => (Fintype.card G : ℚ)⁻¹) j hj

omit [Fintype G] [DecidableEq I] in
private def fixedSubgroup (p : G →* Equiv.Perm I) (i : I) : Subgroup G where
  carrier := {g | p g i = i}
  one_mem' := by change p 1 i = i; rw [map_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro a b ha hb
    change p a i = i at ha
    change p b i = i at hb
    change p (a*b) i = i
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    change p a i = i at ha
    change p a⁻¹ i = i
    apply (p a).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ha]

theorem freq_inv (p : G →* Equiv.Perm I) (i : I) :
    ∃ d : ℕ, 0 < d ∧ freq p i = (d : ℚ)⁻¹ ∧ (d = 1 ↔ ∀ g : G, p g i = i) := by
  let n := (Finset.univ.filter fun g : G => p g i = i).card
  have pos : 0 < n :=
    Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  have card : Nat.card (fixedSubgroup p i) = n := by
    change Nat.card {g : G // p g i = i} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have dvd := Subgroup.card_subgroup_dvd_card (fixedSubgroup p i)
  rw [card,Nat.card_eq_fintype_card] at dvd
  obtain ⟨d,hd⟩ := dvd
  refine ⟨d,?_,?_,?_⟩
  · have h : 0 < Fintype.card G := Fintype.card_pos
    rw [hd] at h
    exact Nat.pos_of_ne_zero fun z => by simp [z] at h
  · change (n : ℚ) / Fintype.card G = _
    have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    rw [hd,Nat.cast_mul,div_mul_eq_div_div,div_self nz,one_div]
  · have all : n = Fintype.card G ↔ ∀ g : G, p g i = i := by
      rw [← Finset.card_univ]
      simp only [n, Finset.card_filter_eq_iff, Finset.mem_univ, true_implies]
    rw [← all,hd]
    exact ⟨fun e => by rw [e,mul_one],fun e => Nat.mul_left_cancel pos (by rw [mul_one,← e])⟩

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
