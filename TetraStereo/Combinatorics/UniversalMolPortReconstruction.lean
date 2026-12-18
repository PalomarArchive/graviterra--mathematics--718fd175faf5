module

-- Adapted for Palomar and Lean 4.37.1 from Graviterra’s 16 December 2026 proof sources.
public import TetraStereo.Combinatorics.UniversalMolPortRecovery
public import TetraStereo.Combinatorics.UniversalMolPortSeparation
public import TetraStereo.Combinatorics.UniversalMolPortSieve

@[expose] public section

/-!
# Reconstruction of finite systems of reversible moves

The split of the arity into b exact roots and r Chebyshev steps is
arbitrary. In particular r = 0 gives the factorial bound. The proof
also accepts independent separation certificates.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A I : Type} [Fintype I] [DecidableEq I]

theorem sieve_determines (b r : ℕ) (n : (Fintype.card I : ℚ) < capacity b r) :
    Determines I (b + r) := by
  rw [← sieve_one] at n
  exact certificate (b+r) (sieve b r) (sieve_bounds b r) n
    (fun s t f g => sieve_sum s t f g b r)

theorem reconstruction_iff (p q : System A I) (k : ℕ) (pos : 0 < k)
    (bound : Fintype.card I < 2^(k+1) ∨ Determines I k) :
    (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  rcases bound with h | h
  · exact logarithmic_iff p q k pos h
  refine ⟨fun ok => recover p q (reduce p q k pos h (shorten p q k ok)),?_⟩
  rintro ⟨u,e⟩ ws _
  exact trace_conjugate p q u e ws

theorem hybrid_iff (p q : System A I) (b r : ℕ) (pos : 0 < b + r)
    (n : (Fintype.card I : ℚ) < capacity b r) :
    (∀ ws, Joint.Short (Fintype.card I) (b + r) ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) :=
  reconstruction_iff p q (b+r) pos (.inr (sieve_determines b r n))

theorem factorial_iff (p q : System A I) (k : ℕ) (pos : 0 < k)
    (small : Fintype.card I < k.factorial) :
    (∀ ws, Joint.Short (Fintype.card I) k ws → trace p ws = trace q ws) ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) := by
  apply hybrid_iff p q k 0 pos
  have h : capacity k 0 = k.factorial := by rw [capacity,cheb_zero]; ring
  rw [h]
  exact_mod_cast small

theorem sparse_iff (p q : System A I) (k : ℕ) (pos : 0 < k)
    (bound : Fintype.card I < 2^(k+1) ∨ Determines I k) :
    ∃ xs : List (List (Word A)), xs.length ≤ 2 * Fintype.card I ∧
      (∀ ws ∈ xs, Joint.Short (Fintype.card I) k ws) ∧
      ((∀ ws ∈ xs, trace p ws = trace q ws) ↔
        ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i)) := by
  obtain ⟨xs,len,short,_,test⟩ := select_tests p q k
  refine ⟨xs,len,short,?_,?_⟩
  · exact fun h => (reconstruction_iff p q k pos bound).mp fun ws n => test.mp h ws n.1
  rintro ⟨u,h⟩ ws _
  exact trace_conjugate p q u h ws

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
