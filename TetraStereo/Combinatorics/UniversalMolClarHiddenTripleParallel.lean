module

public import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleLab
public import TetraStereo.Combinatorics.UniversalMolClarHiddenOverlap

@[expose] public section

/-! # Parallel causal readout on all sextets without inter-tile communication -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n m : ℕ} (l : Layout I J n) {q : Scheme Site (m+1)}

def spectator (_ : Bool) (b : Bool) := embed (zAxis b)
theorem spectator_frame (i) : Frame (spectator i) := zOrtho.frame

def Layout.runs (q : Scheme Site (m+1)) : Scheme (Sites I) (m+1) :=
  ⟨l.groups.symm (fun _ => q.layer,fun _ _ => 0),
    fun z => l.groups.symm (fun k => q.setting ((l.groups z).1 k),fun _ => spectator)⟩

theorem Layout.run_tile (q : Scheme Site (m+1)) (k i) :
    (l.runs q).layer (l.sites (.inl (k,i))) = q.layer i := by
  rw [←l.head_eq (l.runs q).layer,runs,l.groups.apply_symm_apply]

theorem Layout.run_setting (q : Scheme Site (m+1)) (z) :
    l.groups ((l.runs q).setting z) =
      (fun k => q.setting ((l.groups z).1 k),fun _ => spectator) :=
  l.groups.apply_symm_apply _

theorem Layout.run_valid (h : q.Valid) : (l.runs q).Valid := by
  constructor
  · intro z i
    obtain ⟨⟨k,j⟩|⟨k,j⟩,rfl⟩ := l.sites.surjective i
    · rw [←l.head_eq ((l.runs q).setting z),l.run_setting]
      exact h.frame _ j
    rw [←l.rest_eq ((l.runs q).setting z),l.run_setting]
    exact spectator_frame j
  intro z w i e
  obtain ⟨⟨k,j⟩|⟨k,j⟩,rfl⟩ := l.sites.surjective i
  · rw [←l.head_eq ((l.runs q).setting z),←l.head_eq ((l.runs q).setting w),
      l.run_setting,l.run_setting]
    apply h.causal
    intro t a
    exact e (l.sites (.inl (k,t))) (by rw [l.run_tile,l.run_tile]; exact a)
  rw [←l.rest_eq ((l.runs q).setting z),←l.rest_eq ((l.runs q).setting w),
      l.run_setting,l.run_setting]

def Layout.simultaneous (q : Scheme Site (m+1)) := changeGauge (l.runs q)

theorem Layout.simultaneous_valid (h : q.Valid) : (l.simultaneous q).Valid :=
  changeGauge_valid (l.run_valid h)

assert_kernel_only Layout.run_valid
assert_kernel_only Layout.simultaneous_valid

end
end TetraStereo.Clar.Hidden
