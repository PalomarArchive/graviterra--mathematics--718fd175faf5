module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortFive
public import TetraStereo.Combinatorics.UniversalMolPortParity

@[expose] public section

/-!
# What a discrepancy at five tests would require

The sharp degree-five separator bounds a possible difference in fixed counts
by one through 8597 states. A second degree-five statistic treats the index
two stratum separately. Its values at one and one half are 23763 and 363/2.
All remaining contributions lie in the unit interval, so a difference of
one fixed point forces an opposite difference of at least 84 states with
index two stabilizers. These estimates work on arbitrary samples.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
open Joint (hits fixes)

private def scaled (x : ℚ) := sieve 0 5 (3/2 * x)

private theorem scaled_one : scaled 1 = 23763 := by decide +kernel
private theorem scaled_half : scaled (1/2) = 363/2 := by decide +kernel

private def clipped (x : ℚ) := if x = 1/2 then 0 else scaled x

private theorem clipped_bounds (d : ℕ) (hd : 1 < d) :
    0 ≤ clipped (d : ℚ)⁻¹ ∧ clipped (d : ℚ)⁻¹ ≤ 1 := by
  by_cases e : d = 2
  · subst d
    norm_num [clipped]
  have big : (3 : ℚ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have pos : (0 : ℚ) < d := by linarith
  have upper : 3 * (d : ℚ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one pos]; exact big
  have lower : 0 ≤ (d : ℚ)⁻¹ := inv_nonneg.mpr pos.le
  have ne : (d : ℚ)⁻¹ ≠ 1/2 := by linarith only [upper]
  rw [clipped,ite_eq_right ne]
  let y := 2*((0 : ℚ)+2)*(3/2 * (d : ℚ)⁻¹)-1
  obtain ⟨lo,hi⟩ := cheb_bounds 5 y (by unfold y; linarith only [lower])
    (by unfold y; linarith only [upper])
  have val : scaled (d : ℚ)⁻¹ = (1 + cheb 5 y)/2 := by
    change 1 * ((1 + cheb 5 y)/2) = _
    exact one_mul _
  rw [val]
  constructor <;> linarith only [lo,hi]

variable {I G : Type} [Group G] [Fintype G] [DecidableEq I]

/-- Number of sampled states whose stabilizer occupies exactly half the group. -/
def halfCount (p : G →* Equiv.Perm I) (s : Finset I) :=
  (s.filter fun i => freq p i = 1/2).card

private theorem scaled_error (p : G →* Equiv.Perm I) (s : Finset I) :
    0 ≤ (∑ i ∈ s, scaled (freq p i)) - halfCount p s * (363/2 : ℚ) - fixedCount p s * 23763 ∧
    (∑ i ∈ s, scaled (freq p i)) - halfCount p s * (363/2 : ℚ) - fixedCount p s * 23763 ≤ s.card := by
  have part (x : ℚ) : clipped x = scaled x - if x = 1/2 then 363/2 else 0 := by
    by_cases hx : x = 1/2
    · rw [clipped,ite_eq_left hx,ite_eq_left hx,hx,scaled_half,sub_self]
    · rw [clipped,ite_eq_right hx,ite_eq_right hx,sub_zero]
  have one : clipped 1 = 23763 := by rw [clipped,ite_eq_right (by norm_num),scaled_one]
  have z := error_bounds p s clipped clipped_bounds
  rw [one] at z
  simpa only [part,Finset.sum_sub_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,halfCount] using z

theorem halfCount_gap (p q : G →* Equiv.Perm I) (s t : Finset I) (n : s.card ≤ 8597)
    (h : ∀ ws : List G, ws.length ≤ 5 → hits s (fixes p) ws = hits t (fixes q) ws)
    (lt : fixedCount p s < fixedCount q t) :
    halfCount q t + 84 ≤ halfCount p s := by
  have eq : ∑ i ∈ s, scaled (freq p i) = ∑ i ∈ t, scaled (freq q i) := by
    apply sieve_sum s t (fun i => 3/2 * freq p i) (fun i => 3/2 * freq q i) 0 5
    intro j hj
    simp only [mul_pow, ← Finset.mul_sum, moments p q s t 5 h j hj]
  have diff : (fixedCount p s : ℚ) + 1 ≤ fixedCount q t := by exact_mod_cast lt
  have size : (s.card : ℚ) ≤ 8597 := by exact_mod_cast n
  by_contra! fail
  have small : (halfCount p s : ℚ) ≤ halfCount q t + 83 := by
    exact_mod_cast (show halfCount p s ≤ halfCount q t + 83 by omega)
  linarith only [diff,size,small,eq,(scaled_error p s).2,(scaled_error q t).1]

theorem five_near (p q : G →* Equiv.Perm I) (s t : Finset I) (n : s.card ≤ 8597)
    (h : ∀ ws : List G, ws.length ≤ 5 → hits s (fixes p) ws = hits t (fixes q) ws) :
    fixedCount q t ≤ fixedCount p s + 1 := by
  have eq := five_sum s t _ _ (moments p q s t 5 h)
  have u := (error_bounds p s five five_bounds).2
  have v := (error_bounds q t five five_bounds).1
  rw [five_one] at u v
  have size : (s.card : ℚ) ≤ 8597 := by exact_mod_cast n
  by_contra! lt
  have gap : (fixedCount p s : ℚ) + 2 ≤ fixedCount q t := by
    exact_mod_cast (show fixedCount p s + 2 ≤ fixedCount q t by omega)
  linarith only [eq,u,v,size,gap]

private theorem has_index_two (p : G →* Equiv.Perm I) (s : Finset I)
    (pos : 0 < halfCount p s) : ∃ K : Subgroup G, K.index = 2 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨K,idx,_⟩ := freq_half p i (Finset.mem_filter.mp hi).2
  exact ⟨K,idx⟩

theorem five_gap_on (p q : G →* Equiv.Perm I) (s t : Finset I) (n : s.card ≤ 8597)
    (h : ∀ ws : List G, ws.length ≤ 5 → hits s (fixes p) ws = hits t (fixes q) ws) :
    fixedCount p s = fixedCount q t ∨
      ((∃ K : Subgroup G, K.index = 2) ∧ fixedCount p s % 2 ≠ fixedCount q t % 2) := by
  have same := h [] (Nat.zero_le _)
  rw [Joint.hits_nil,Joint.hits_nil] at same
  have m : t.card ≤ 8597 := same ▸ n
  have rev : ∀ ws : List G, ws.length ≤ 5 → hits t (fixes q) ws = hits s (fixes p) ws :=
    fun ws len => (h ws len).symm
  rcases lt_trichotomy (fixedCount p s) (fixedCount q t) with lt|eq|gt
  · have large := halfCount_gap p q s t n h lt
    have near := five_near p q s t n h
    exact .inr ⟨has_index_two p s (by omega),by omega⟩
  · exact .inl eq
  · have large := halfCount_gap q p t s m rev gt
    have near := five_near q p t s m rev
    exact .inr ⟨has_index_two q t (by omega),by omega⟩

theorem five_gap [Fintype I] (p q : G →* Equiv.Perm I) (n : Fintype.card I ≤ 8597)
    (h : ∀ ws : List G, ws.length ≤ 5 →
      hits Finset.univ (fixes p) ws = hits Finset.univ (fixes q) ws) :
    fixedCount p Finset.univ = fixedCount q Finset.univ ∨
      ((∃ K : Subgroup G, K.index = 2) ∧
        fixedCount p Finset.univ % 2 ≠ fixedCount q Finset.univ % 2) :=
  five_gap_on p q _ _ (by simpa only [Finset.card_univ] using n) h

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
