module

public import TetraStereo.HollowDiameterGrid
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! A prime mesh covers any compactly contained set by cells whose
lower corners reduce injectively to the discrete torus. -/
open Set MeasureTheory
noncomputable section
namespace Hollow.Diameter
variable {d p j : ℕ} {K A : Set (Space d)}

def Margin (A K : Set (Space d)) (ε : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y, ‖y-x‖ ≤ ε → y ∈ K

def cell (p : ℕ) (x : Space d) :=
  Icc x (fun i => x i + 1/(p:ℝ))

theorem cell_mass (x : Space d) (p : ℕ) :
    volume.real (cell p x) = 1/(p:ℝ)^d := by
  have h : x ≤ fun i => x i + 1/(p:ℝ) :=
    fun _ => le_add_of_nonneg_right (by positivity)
  rw [cell,Measure.real,Real.volume_Icc_pi_toReal h]
  simp

theorem nearest (x : Space d) (hp : 0 < p) : ∃ y : Space d, ∃ z : Fin d → ℤ,
    (∀ i, (p:ℝ)*y i = z i) ∧ x ∈ cell p y ∧ ‖y-x‖ ≤ 1/(p:ℝ) := by
  let z := fun i => ⌊(p:ℝ)*x i⌋
  let y : Space d := fun i => (z i : ℝ)/p
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have eq (i : Fin d) : (p:ℝ)*y i = z i := mul_div_cancel₀ _ pp.ne'
  have lo (i : Fin d) : y i ≤ x i :=
    (mul_le_mul_iff_right₀ pp).mp ((eq i).le.trans (Int.floor_le _))
  have hi (i : Fin d) : x i ≤ y i + 1/(p:ℝ) := by
    apply (mul_le_mul_iff_right₀ pp).mp
    rw [mul_add,eq,mul_div_cancel₀ _ pp.ne']
    exact (Int.lt_floor_add_one _).le
  refine ⟨y,z,eq,⟨lo,hi⟩,(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)⟩
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (lo i))]
  linarith only [hi i]

theorem mesh_upper [NeZero p] (hs : Separated K)
    (ha : Margin A K (1/(p:ℝ))) :
    volume.real A ≤ ((grid p K 1).card:ℝ) / (p:ℝ)^d := by
  classical
  have pick (u : ↥(grid p K 1)) : ∃ x ∈ K, ∃ z : Fin d → ℤ,
      (∀ i, (p:ℝ)*x i = z i) ∧ (fun i => (z i : ZMod p)) = u.val := by
    simpa using mem_grid.mp u.property
  choose f hf g hg rg using pick
  let C := fun u => cell p (f u)
  have sk : A ⊆ ⋃ u, C u := by
    intro x hx
    obtain ⟨y,z,he,inc,hb⟩ := nearest x (Nat.pos_of_ne_zero (NeZero.ne p))
    have ky := ha x hx y hb
    let u : ↥(grid p K 1) := ⟨_,mem_grid.mpr ⟨y,ky,z,by simpa using he,rfl⟩⟩
    have ye : f u = y := by
      apply hs _ (hf u) _ ky
      refine integral (p := p) (z := g u - z) (fun i => ?_) (fun i => ?_)
      · simp only [Pi.sub_apply,mul_sub,hg,he,Int.cast_sub]
      · have red : (g u i : ZMod p) = (z i : ZMod p) := congrFun (rg u) i
        simp only [Pi.sub_apply,Int.cast_sub,red,sub_self]
    exact mem_iUnion.mpr ⟨u,by simpa only [C,ye] using inc⟩
  have fin : IsCompact (⋃ u, C u) := isCompact_iUnion (fun _ => isCompact_Icc)
  refine (measureReal_mono sk fin.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le C).trans ?_)
  simp [C,cell_mass,div_eq_mul_inv]


variable {ε : ℝ}
theorem small_grid (ep : 0 < ε) (N : ℝ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ 1/(p:ℝ) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max N (1/ε))
  obtain ⟨p,hpn,hprime⟩ := Nat.exists_infinite_primes n
  have key := hn.trans_le (by exact_mod_cast hpn : (n:ℝ) ≤ p)
  refine ⟨p,hprime,(le_max_left _ _).trans_lt key,?_⟩
  exact (div_le_iff₀ (by exact_mod_cast hprime.pos : (0:ℝ)<p)).mpr
    (by rw [mul_comm];exact (div_le_iff₀ ep).mp ((le_max_right _ _).trans key.le))

theorem packing (hs : Separated K) (ep : 0 < ε) (ha : Margin A K ε) :
    volume.real A ≤ 1 := by
  obtain ⟨q,pr,_,eq⟩ := small_grid ep 0
  let : Fact q.Prime := ⟨pr⟩
  refine (mesh_upper (p := q) hs (fun x hx y h => ha x hx y (h.trans eq))).trans ?_
  apply (div_le_one (pow_pos (by exact_mod_cast pr.pos : (0:ℝ)<q) _)).mpr
  have aux : (grid q K 1).card ≤ q^d := by
    simpa [Fintype.card_fun,ZMod.card] using (grid q K 1).card_le_univ
  exact_mod_cast aux

theorem packing_sum (hs : Separated K) (ep : 0 < ε) (ha : Margin A K ε)
    (cv : Convex ℝ K) (hj : 0 < j) (miss : ∀ x ∈ K, (j:ℝ) • x ∉ Lattice d) :
    (j:ℝ)*volume.real A ≤ 1 := by
  by_contra! bad
  obtain ⟨q,pr,lt,eq⟩ := small_grid ep (((j:ℝ)+1)/(j*volume.real A-1)+1)
  let : Fact q.Prime := ⟨pr⟩
  have l : (1:ℝ)<q := by exact_mod_cast pr.one_lt
  have qp : 0 < (q:ℝ)^d := pow_pos (by linarith) _
  have upper := mesh_upper (p := q) hs (fun x hx y h => ha x hx y (h.trans eq))
  have f := finite_estimate (p := q) cv hj miss
  have pr' := pr.one_lt
  have ctr : (j:ℝ)*(((q:ℝ)-1) * (grid q K 1).card) ≤ (q:ℝ)^d * (q + (j:ℝ)) := by
    have bound := Nat.cast_le (α := ℝ) |>.mpr f
    push_cast [Nat.cast_sub pr'.le] at bound
    exact bound
  have key : ((q:ℝ)-1) * (j*volume.real A) ≤ (q:ℝ)+j := by
    apply (mul_le_mul_iff_right₀ qp).mp
    have hs' := mul_le_mul_of_nonneg_left ((le_div_iff₀ qp).mp upper)
      (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr l.le))
    linarith only [ctr,hs']
  have sharp := (div_lt_iff₀ (sub_pos.mpr bad)).mp (lt_sub_iff_add_lt.mpr lt)
  linarith only [key,sharp]

end Hollow.Diameter
assert_kernel_only Hollow.Diameter.packing
assert_kernel_only Hollow.Diameter.packing_sum
assert_kernel_only Hollow.Diameter.nearest
assert_kernel_only Hollow.Diameter.cell_mass
assert_kernel_only Hollow.Diameter.mesh_upper
#print axioms Hollow.Diameter.mesh_upper
