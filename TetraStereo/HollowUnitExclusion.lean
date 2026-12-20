module

public import TetraStereo.HollowMove

@[expose] public section

/-! Maximal hollow lattice polytopes cannot be contained in an integral
slab of width one. The scalar affine shear below need not be homogeneous. -/
noncomputable section
open Set
namespace Hollow.Marked
open Diameter
variable {k : ℕ} {P : Set (Space (k+1))} {K : Set (Space k × Space 1)}

theorem unit_exclusion (kp : 0 < k) (p : Simplex.MaximalPoly 1 P)
    (e : Space (k+1) ≃ₗ[ℝ] (Space k × Space 1))
    (grid : e '' Diameter.Lattice (k+1) = Lattice k ×ˢ Lattice 1)
    {b : Space (k+1)} (hb : b ∈ Diameter.Lattice (k+1))
    (ke : K = e '' move P b)
    (l : Space k →ᵃ[ℝ] ℝ) (li : ∀ x ∈ Lattice k, ∃ m : ℤ, l x = m)
    (slab : ∀ x t, (x,t) ∈ K → l x ≤ t 0 ∧ t 0 ≤ l x + 1) : False := by
  let t₀ : Space 1 →ₗ[ℝ] ℝ := LinearMap.proj 0
  let g : Space k × Space 1 →ₗ[ℝ] Space 1 := LinearMap.pi
    (fun _ => t₀.comp (LinearMap.snd ℝ (Space k) (Space 1)) -
      l.linear.comp (LinearMap.fst ℝ (Space k) (Space 1)))
  let π := g.comp e.toLinearMap
  obtain ⟨m,m0⟩ := li 0 ⟨0,by ext; simp⟩
  have lin (x) : l.linear x = l x - m := by
    have h : l.linear (x-0) = l x - l 0 := l.linear_apply_vsub x 0
    rwa [sub_zero,m0] at h
  have onto : π '' Diameter.Lattice (k+1) = Lattice 1 := by
    change (g ∘ e) '' _ = _
    rw [image_comp,grid]
    apply Subset.antisymm
    · rintro _ ⟨⟨x,t⟩,⟨hx,⟨z,rfl⟩⟩,rfl⟩
      obtain ⟨i,hi⟩ := li x hx
      refine ⟨fun _ => z 0 - (i-m),?_⟩
      ext j
      change ((z 0 - (i-m) : ℤ):ℝ) = (z 0:ℝ) - l.linear x
      simp [lin,hi]
    intro t ht
    refine ⟨(0,t),⟨⟨0,by ext; simp⟩,ht⟩,?_⟩
    ext i
    change t 0 - l.linear 0 = t i
    rw [map_zero,sub_zero,Subsingleton.elim i 0]
  obtain ⟨z,hz,hi⟩ := p.projection π onto (by omega)
  change (↑(1:ℕ) : ℝ) • z ∈ interior (π '' P) at hi
  simp only [Nat.cast_one,one_smul] at hi
  have hb' : π b ∈ Lattice 1 := by rw [← onto]; exact mem_image_of_mem _ hb
  obtain ⟨w,ew⟩ := Simplex.lattice_sub hz hb'
  have mem : (fun i => (w i:ℝ)) ∈ interior (π '' move P b) := by
    rw [move_image,move_interior]
    exact ⟨z,hi,ew.symm⟩
  have bounds (t : Space 1) (ht : t ∈ π '' move P b) : (m:ℝ) ≤ t 0 ∧ t 0 ≤ (m:ℝ)+1 := by
    obtain ⟨x,hx,rfl⟩ := ht
    obtain ⟨lo,up⟩ := slab (e x).1 (e x).2 (by rw [ke];exact mem_image_of_mem _ hx)
    change (m:ℝ) ≤ (e x).2 0 - l.linear (e x).1 ∧ (e x).2 0 - l.linear (e x).1 ≤ (m:ℝ)+1
    rw [lin]
    constructor <;> linarith
  let h := fun r : ℝ => fun i => (w i:ℝ) + r
  have ct : Continuous h := by unfold h;fun_prop
  have ne := ct.tendsto' 0 _ (show h 0 = (fun i => (w i:ℝ)) by ext; simp [h]) |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp mem)
  obtain ⟨s,hs,lo⟩ := ne.exists_lt
  obtain ⟨r,hr,up⟩ := ne.exists_gt
  have lb : (m:ℝ) ≤ (w 0:ℝ)+s := (bounds _ lo).1
  have ub : (w 0:ℝ)+r ≤ (m:ℝ)+1 := (bounds _ up).2
  have lt : m < w 0 := by exact_mod_cast (show (m:ℝ) < w 0 by linarith)
  have gt : w 0 < m+1 := by exact_mod_cast (show (w 0:ℝ) < (m:ℝ)+1 by linarith)
  omega

end Hollow.Marked
assert_kernel_only Hollow.Marked.unit_exclusion
#print axioms Hollow.Marked.unit_exclusion
