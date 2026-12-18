module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortTransfer
public import TetraStereo.Combinatorics.UniversalMolPortMoments
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

/-!
# Index-two restrictions preserve the parity of the fixed population

An element outside the subgroup acts by an involution on its fixed
points. Those it moves occur in pairs. This argument requires only
the sampled population to be finite and invariant.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {I G : Type} [Group G]

private theorem involution_parity [DecidableEq I] (f : Equiv.Perm I) (s : Finset I)
    (stable : ∀ i ∈ s, f i ∈ s) (twice : ∀ i ∈ s, f (f i) = i) :
    s.card % 2 = (s.filter fun i => f i = i).card % 2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, f i = i
    · rw [Finset.card_filter_eq_iff.mpr all]
    obtain ⟨i,h⟩ := not_forall.mp all
    obtain ⟨hi,ne⟩ := Classical.not_imp.mp h
    let t := (s.erase i).erase (f i)
    have mem : f i ∈ s.erase i := Finset.mem_erase.mpr ⟨ne,stable i hi⟩
    have sub : t ⊂ s := (Finset.erase_ssubset mem).trans (Finset.erase_ssubset hi)
    have closed (j : I) (hj : j ∈ t) : f j ∈ t := by
      obtain ⟨a,b,c⟩ : j ≠ f i ∧ j ≠ i ∧ j ∈ s := by simpa [t] using hj
      exact Finset.mem_erase.mpr ⟨f.injective.ne b, Finset.mem_erase.mpr
        ⟨fun e => a (f.injective (e.trans (twice i hi).symm)),stable j c⟩⟩
    have eq : (t.filter fun j => f j = j) = (s.filter fun j => f j = j) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨sub.1 (Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2⟩
      intro hj
      obtain ⟨hj,e⟩ := Finset.mem_filter.mp hj
      have n : j ≠ i := by rintro rfl; exact ne e
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun a => n (f.injective (e.trans a)),Finset.mem_erase.mpr ⟨n,hj⟩⟩,e⟩
    have smaller := ih t sub closed (fun j hj => twice j (sub.1 hj))
    rw [eq] at smaller
    have size : t.card + 2 = s.card := by
      rw [show t.card + 2 = t.card + 1 + 1 from rfl,Finset.card_erase_add_one mem,
        Finset.card_erase_add_one hi]
    omega

theorem fixed_parity (a : G →* Equiv.Perm I) (s : Finset I)
    (inv : ∀ g i, i ∈ s → a g i ∈ s) (K : Subgroup G) (idx : K.index = 2) :
    fixedCount (a.comp K.subtype) s % 2 = fixedCount a s % 2 := by
  classical
  obtain ⟨g,_,cover⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp idx
  let t := s.filter (fun i => ∀ k : K, a k.val i = i)
  have stable (i : I) (hi : i ∈ t) : a g i ∈ t := by
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨inv g i m,fun k => ?_⟩
    have mem := (Subgroup.normal_of_index_eq_two idx).conj_mem' k.val k.property g
    rw [← Equiv.Perm.mul_apply,← map_mul,
      show k.val * g = g * (g⁻¹ * k.val * g) by simp [mul_assoc],
      map_mul,Equiv.Perm.mul_apply,h ⟨_,mem⟩]
  have twice (i : I) (hi : i ∈ t) : a g (a g i) = i := by
    rw [← Equiv.Perm.mul_apply,← map_mul]
    exact (Finset.mem_filter.mp hi).2 ⟨g*g,Subgroup.mul_self_mem_of_index_two idx g⟩
  have eq : (t.filter fun i => a g i = i) = s.filter (fun i => ∀ b : G, a b i = i) := by
    ext i
    simp only [t,Finset.mem_filter]
    constructor
    · rintro ⟨⟨m,h⟩,e⟩
      refine ⟨m,fun b => ?_⟩
      rcases cover b with k | k
      · have r : a (b*g) i = i := h ⟨_,k⟩
        rwa [map_mul,Equiv.Perm.mul_apply,e] at r
      exact h ⟨_,k⟩
    exact fun h => ⟨⟨h.1,fun k => h.2 k.val⟩,h.2 g⟩
  have parity := involution_parity (a g) t stable twice
  rw [eq] at parity
  exact parity

theorem freq_half [Fintype G] [DecidableEq I] (p : G →* Equiv.Perm I) (i : I)
    (h : freq p i = 1/2) : ∃ K : Subgroup G, K.index = 2 ∧ ∀ g, g ∈ K ↔ p g i = i := by
  let _ : MulAction G I := {
    smul := fun g x => p g x
    one_smul := fun x => by change p 1 x = x; simp
    mul_smul := fun g k x => by change p (g*k) x = p g (p k x); rw [map_mul]; rfl }
  let K := MulAction.stabilizer G i
  refine ⟨K,?_,fun _ => Iff.rfl⟩
  have card : Nat.card K = (Finset.univ.filter fun g : G => p g i = i).card := by
    change Nat.card {g : G // p g i = i} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have nz : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold freq at h
  rw [← card,div_eq_div_iff nz (by decide),one_mul] at h
  have eq : Nat.card K * 2 = Fintype.card G := by exact_mod_cast h
  apply Nat.mul_left_cancel (show 0 < Nat.card K from Nat.card_pos)
  rw [K.card_mul_index,Nat.card_eq_fintype_card,eq]

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
