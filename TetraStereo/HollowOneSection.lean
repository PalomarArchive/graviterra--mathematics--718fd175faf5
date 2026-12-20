module

public import TetraStereo.HollowWideSection
public import TetraStereo.HollowHalfConclusion

@[expose] public section

/-! At a rank-one mark the constant test gives D = 2, so the
unweighted width-two obstruction takes over from the wide-section
estimate in higher rank. -/
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {d : ℕ} {K : Set (Space 1 × Space d)}

theorem one_narrow (hd : 2 ≤ d)
    (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (hol : Disjoint (Lattice d) (interior (fibre K 0)))
    (p : Simplex.LatticePolytope (base K)) (ha : (0:Space 1) ∈ interior (base K))
    (mark : First (base K) 0 2) (higher : LargeExtensions K 2)
    (big : (f 2 (d-1):ℝ)^2 ≤ ((1+d).factorial:ℝ)*volume.real K) :
    ¬ WidthAt (fibre K 0) (1+2/max (2:ℝ) ((Nat.factorial 1:ℝ)*volume.real (base K))) := by
  have le := mark (AffineMap.const ℝ (Space 1) 1) rfl (fun _ _ => zero_le_one)
  change ((1+1).factorial:ℝ) * (∫ _ in base K, (1:ℝ)) ≤ 2^2 at le
  rw [setIntegral_const,smul_eq_mul,mul_one] at le
  norm_num at le
  have eq : max (2:ℝ) ((Nat.factorial 1:ℝ)*volume.real (base K)) = 2 :=
    max_eq_left (by norm_num; linarith)
  rw [eq,show (1:ℝ)+2/2=2 by norm_num]
  intro w
  have bound (i : ℕ) (hi : 2 ≤ i) (u : Space d →ₗ[ℝ] Space i)
      (hu : u '' Lattice d = Lattice i) :
      ((1+i).factorial:ℝ)*volume.real (appendImage K u) ≤
        (Half.weight i:ℝ)*volume.real (u '' fibre K 0) := by
    have l := appended hk cv full zero_lt_one p ha mark (by norm_num) (by omega) u hu
    rw [eq] at l
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(i-1))
    apply l.trans
    unfold Half.weight
    push_cast
    rw [← pow_mul,show 2*i = i+1+(i-1) by omega,pow_add]
    exact le_of_eq (by ring)
  have ff : Convex ℝ (fibre K 0) := cv.linear_preimage (LinearMap.inr ℝ (Space 1) _)
  have strict := Half.obstruction hd (compact hk 0) ff (fibre_full cv full ha) hol w
    (fun i hi lt u hu => (higher i (by omega) lt u hu).le.trans (bound i hi u hu))
  have top := bound d hd LinearMap.id (image_id _)
  have id : appendImage K (LinearMap.id : Space d →ₗ[ℝ] Space d) = K := image_id _
  rw [id, show (LinearMap.id : Space d →ₗ[ℝ] Space d) '' fibre K 0 = fibre K 0 from
    image_id _] at top
  exact strict.not_ge (big.trans top)

end Hollow.Marked
assert_kernel_only Hollow.Marked.one_narrow
#print axioms Hollow.Marked.one_narrow
