module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleParallel
public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleSignal

@[expose] public section

/-! # Equalized branch phases multiply over parallel sextets -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n m : ℕ} (l : Layout I J n) {q : Scheme Site (m+1)} {c : ℝ}

def localAmp (q : Scheme Site (m+1)) (b : Bool) (z : Site → Bool) :=
  block (q.setting z) b z

structure PhaseData (q : Scheme Site (m+1)) (c : ℝ) : Prop where
  valid : q.Valid
  equal : ∀ z, Complex.normSq (localAmp q false z) = Complex.normSq (localAmp q true z)
  mass : ∑ z, Complex.normSq (localAmp q true z) = 1
  signal : (∑ z, swing (localAmp q false z) (localAmp q true z)) = (c:ℂ)

theorem third_data : PhaseData Triple.readout (3/5) := by
  refine ⟨readout_valid,amp_equal,amp_total true,?_⟩
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using! triple_signal

def Layout.traced (q : Scheme Site (m+1)) (b : Bool) (z : Bits I) :=
  observed ((l.simultaneous q).setting z) (l.branch b) z

theorem Layout.traced_factor (b) (z : Bits I) :
    l.traced q b z =
      (∏ k, localAmp q b ((l.groups z).1 k)) *
        (∏ j, residue spectator ((l.groups z).2 j)) := by
  change observed (gauge ((l.runs q).setting z)) (l.branch b) z = _
  rw [l.factor,l.run_setting]
  rfl

theorem Layout.traced_equal (h : PhaseData q c) (z : Bits I) :
    Complex.normSq (l.traced q false z) = Complex.normSq (l.traced q true z) := by
  simp only [l.traced_factor,map_mul,map_prod,h.equal]

theorem Layout.traced_total (h : PhaseData q c) :
    (∑ z, Complex.normSq (l.traced q true z)) = 1 := by
  let T (_ : Fin n) z := Complex.normSq (localAmp q true z)
  let U (_ : J) z := Complex.normSq (residue spectator z)
  have t (k) : ∑ z, T k z = 1 := h.mass
  have u (j) : ∑ z, U j z = 1 := by
    simpa only [U,Complex.normSq_eq_norm_sq,sq] using residue_total spectator_frame
  have a := l.total T U
  simp only [t,u,prod_const_one,mul_one] at a
  simpa only [l.traced_factor,map_mul,map_prod] using a

theorem Layout.traced_signal (h : PhaseData q c) :
    (∑ z, swing (l.traced q false z) (l.traced q true z)) = (c:ℂ)^n := by
  let T (_ : Fin n) z := swing (localAmp q false z) (localAmp q true z)
  let U (_ : J) z := (Complex.normSq (residue spectator z) : ℂ)
  have t (k) : ∑ z, T k z = c := h.signal
  have u (j) : ∑ z, U j z = 1 := by
    simp only [U,Complex.normSq_eq_conj_mul_self,residue_unit spectator_frame]
  have a := l.total T U
  simp only [t,u,prod_const,card_univ,Fintype.card_fin,one_pow,mul_one] at a
  simpa only [l.traced_factor,swing_mul,swing_prod,swing_self,map_prod,Complex.ofReal_prod] using a

assert_kernel_only third_data
assert_kernel_only Layout.traced_equal
assert_kernel_only Layout.traced_total
assert_kernel_only Layout.traced_signal

end
end TetraStereo.Clar.Hidden
