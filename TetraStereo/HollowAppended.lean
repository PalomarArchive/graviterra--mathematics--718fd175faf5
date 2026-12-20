module

public import TetraStereo.HollowUniversal
public import TetraStereo.HollowMarkedInterior

@[expose] public section

/-! Volume control after appending any positive-rank lattice quotient of
the fibre coordinates to the base projection. -/
noncomputable section
open Set MeasureTheory
namespace Hollow.Marked
open Diameter
variable {k d i : ℕ} {K : Set (Space k × Space d)} {a : Space k} {G : ℝ}

def appendImage (K : Set (Space k × Space d)) (f : Space d →ₗ[ℝ] Space i) :=
  (fun p : Space k × Space d => (p.1, f p.2)) '' K

theorem append_base (K : Set (Space k × Space d)) (f : Space d →ₗ[ℝ] Space i) :
    base (appendImage K f) = base K := by
  unfold base appendImage
  rw [image_image]

theorem append_fibre (K : Set (Space k × Space d)) (f : Space d →ₗ[ℝ] Space i)
    (x : Space k) : fibre (appendImage K f) x = f '' fibre K x := by
  ext z
  constructor
  · rintro ⟨⟨y,t⟩, h, e⟩
    change (y, f t) = (x,z) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨t,h,rfl⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨(x,t),h,rfl⟩

theorem append_full (full : (interior K).Nonempty)
    (f : Space d →ₗ[ℝ] Space i) (onto : f '' Lattice d = Lattice i) :
    (interior (appendImage K f)).Nonempty := by
  let F : Space k × Space d →ₗ[ℝ] Space k × Space i := LinearMap.id.prodMap f
  obtain ⟨s,hs,_⟩ := Simplex.split_lattice f onto
  have sur : Function.Surjective F := by
    rintro ⟨x,y⟩
    exact ⟨(x,s y),Prod.ext rfl (hs y)⟩
  exact (full.image F).mono ((F.isOpenMap_of_finiteDimensional sur).image_interior_subset K)

/-- Projection-specific lift at an arbitrary interior lattice mark. -/
theorem appended_at (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (kp : 0 < k) (p : Simplex.LatticePolytope (base K))
    (lat : a ∈ Lattice k) (ha : a ∈ interior (base K))
    (mark : First (base K) a G) (gp : 0 ≤ G) (ip : 0 < i)
    (f : Space d →ₗ[ℝ] Space i) (onto : f '' Lattice d = Lattice i) :
    ((k+i).factorial:ℝ) * volume.real (appendImage K f) *
      (max G ((k.factorial:ℝ) * volume.real (base K)))^(i-1) ≤
    (i.factorial:ℝ) * volume.real (f '' fibre K a) * (G^2)^i := by
  cases i with
  | zero => exact (lt_irrefl 0 ip).elim
  | succ j =>
    let F : Space k × Space d →ₗ[ℝ] Space k × Space (j+1) := LinearMap.id.prodMap f
    have ac : IsCompact (appendImage K f) := hk.image F.continuous_of_finiteDimensional
    have av : Convex ℝ (appendImage K f) := cv.linear_image F
    have ab := append_base K f
    have ai : a ∈ interior (base (appendImage K f)) := by rwa [ab]
    have positive := mass_positive ac av (append_full full f onto) ai
    have wp := mul_pos (by positivity : 0 < (k.factorial:ℝ))
      (volume_positive p.compact ⟨_,ha⟩)
    have h := lift ac av kp ai positive wp (by rw [ab]) gp
      (by rw [ab]; exact universal_at kp p lat ha) (by rwa [ab])
    rw [mass, append_fibre] at h
    exact h

theorem appended (hk : IsCompact K) (cv : Convex ℝ K) (full : (interior K).Nonempty)
    (kp : 0 < k) (p : Simplex.LatticePolytope (base K))
    (ha : (0:Space k) ∈ interior (base K))
    (mark : First (base K) 0 G) (gp : 0 ≤ G) (ip : 0 < i)
    (f : Space d →ₗ[ℝ] Space i) (onto : f '' Lattice d = Lattice i) :
    ((k+i).factorial:ℝ) * volume.real (appendImage K f) *
      (max G ((k.factorial:ℝ) * volume.real (base K)))^(i-1) ≤
    (i.factorial:ℝ) * volume.real (f '' fibre K 0) * (G^2)^i :=
  appended_at hk cv full kp p ⟨0, by ext; simp⟩ ha mark gp ip f onto

/-- A sufficiently large body with a wide hollow central fibre has a concrete
small appended image. No minimization over projections is needed. -/
theorem appended_restart {g : ℕ} (hk : IsCompact K) (cv : Convex ℝ K)
    (full : (interior K).Nonempty) (kp : 2 ≤ k) (hd : 2 ≤ d)
    (p : Simplex.LatticePolytope (base K)) (ha : (0:Space k) ∈ interior (base K))
    (mark : First (base K) 0 g) (gp : 6 ≤ g)
    (hol : Disjoint (Lattice d) (interior (fibre K 0)))
    (w : WidthAt (fibre K 0) (1+2/max (g:ℝ) ((k.factorial:ℝ)*volume.real (base K))))
    (big : (f g (d-1) : ℝ)^2 ≤ ((k+d).factorial:ℝ) * volume.real K) :
    ∃ i, 2 ≤ i ∧ i < d ∧ ∃ u : Space d →ₗ[ℝ] Space i,
      u '' Lattice d = Lattice i ∧ ((k+i).factorial:ℝ) * volume.real (appendImage K u) <
        (f g (i-1) : ℝ)^2 := by
  let D := max (g:ℝ) ((k.factorial:ℝ)*volume.real (base K))
  have gd : (g:ℝ) ≤ D := le_max_left _ _
  have nn : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have dn : 0 ≤ D := nn.trans gd
  have ff : Convex ℝ (fibre K 0) := cv.linear_preimage (LinearMap.inr ℝ (Space k) _)
  have dg : 3*D ≤ (g:ℝ)^2 := mark.denominator kp (by exact_mod_cast gp)
  have lift := fun i (hi : 2 ≤ i) (u : Space d →ₗ[ℝ] Space i)
      (hu : u '' Lattice d = Lattice i) =>
    appended hk cv full (by omega) p ha mark nn (by omega) u hu
  by_contra! bad
  have lo : ∀ i, 2 ≤ i → i < d → ∀ Q : Set (Space i),
      Integral.Descent.Image (fibre K 0) Q → HighCheck.Floor g D i (volume.real Q) := by
    rintro i hi lt _ ⟨u,rfl,hu⟩
    exact (mul_le_mul_of_nonneg_right (bad i hi lt u hu) (pow_nonneg dn _)).trans
      (lift i hi u hu)
  have strict := HighCheck.wide hd (compact hk 0) ff (fibre_full cv full ha) hol gp gd dg w lo
  have top := lift d hd LinearMap.id (image_id _)
  have eq : appendImage K (LinearMap.id : Space d →ₗ[ℝ] Space d) = K := image_id _
  rw [eq, show (LinearMap.id : Space d →ₗ[ℝ] Space d) '' fibre K 0 = fibre K 0 from
    image_id _] at top
  exact strict.not_ge ((mul_le_mul_of_nonneg_right big (pow_nonneg dn _)).trans top)

end Hollow.Marked
assert_kernel_only Hollow.Marked.appended_restart
#print axioms Hollow.Marked.appended_restart
assert_kernel_only Hollow.Marked.append_base
assert_kernel_only Hollow.Marked.append_fibre
assert_kernel_only Hollow.Marked.append_full
assert_kernel_only Hollow.Marked.appended_at
assert_kernel_only Hollow.Marked.appended
#print axioms Hollow.Marked.appended_at
#print axioms Hollow.Marked.appended
