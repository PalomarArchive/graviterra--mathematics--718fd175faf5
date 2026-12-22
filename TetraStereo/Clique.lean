module

public import TetraStereo.Attachment
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! # An explicit invertible chart for a regular simplex -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
def diag (h : ℝ) := (1+h)^2 * ((1+h)^2 - 1)
def rest (h : ℝ) := h^2 * (h^2 - 1)

theorem exists_chart (n : ℕ) :
    ∃ h : ℝ, (n : ℝ)*h^2 + 2*h = 1 ∧ diag h ≠ rest h ∧
      diag h - rest h + (n:ℝ)*rest h ≠ 0 := by
  let x := Real.sqrt ((n:ℝ)+1)
  have hx : 0 < x := by unfold x; positivity
  have hx2 : x^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  let h := (1+x)⁻¹
  have hh : 0 < h := by unfold h; positivity
  have h1 : h*(1+x) = 1 := inv_mul_cancel₀ (by positivity)
  have eq : (n:ℝ)*h^2+2*h = 1 := by
    linear_combination (h*(1+x) + 1 - 2*h) * h1 - h^2 * hx2
  refine ⟨h,eq,?_,?_⟩
  · apply sub_ne_zero.mp
    rw [show diag h - rest h = 2*h*(h+1)*(1+2*h) by unfold diag rest; ring]
    positivity
  have e : diag h - rest h + (n:ℝ)*rest h = (h+1)*(2*h^2+5*h-1) := by
    unfold diag rest
    linear_combination (h^2-1)*eq
  rw [e]
  apply mul_ne_zero (by positivity)
  intro z
  have t : (n:ℝ)-5 = 3*x := by
    linear_combination -(1+x)^2*z + (2*h*(1+x)+2+5*(1+x))*h1 - hx2
  have a : (n:ℝ)^2 - 19*n + 16 = 0 := by
    linear_combination ((n:ℝ)-5+3*x)*t + 9*hx2
  rcases le_or_gt n 0 with b|b
  · have : n = 0 := by omega
    subst n
    norm_num at a
  rcases le_or_gt n 18 with k|k
  · have hb : (1:ℝ) ≤ n := by exact_mod_cast b
    have hk : (n:ℝ) ≤ 18 := by exact_mod_cast k
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hk)]
  have hk : (19:ℝ) ≤ n := by exact_mod_cast k
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℝ) n)]

omit [Fintype Ω] in
theorem solve {h : ℝ} {t : Ω → ℝ}
    (e : diag h ≠ rest h) (ne : diag h - rest h + (S.card:ℝ)*rest h ≠ 0)
    (eq : ∀ i ∈ S, ∑ j ∈ S, t j * (if i = j then diag h else rest h) = 0) :
    ∀ i ∈ S, t i = 0 := by
  let z := ∑ j ∈ S, t j
  have f (i : Ω) (hi : i ∈ S) : t i * (diag h - rest h) + z * rest h = 0 := by
    rw [← eq i hi]
    simp only [show z = ∑ j ∈ S, t j from rfl,Finset.sum_mul]
    have d : t i * (diag h - rest h) =
        ∑ j ∈ S, if i = j then t j * (diag h - rest h) else 0 := by simp [hi]
    rw [d,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  have k : z * (diag h - rest h + (S.card:ℝ)*rest h) = 0 := by
    have g := Finset.sum_eq_zero f
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at g
    unfold z at *
    linear_combination g
  have hz := (mul_eq_zero.mp k).resolve_right ne
  intro i hi
  have g := f i hi
  rw [hz,zero_mul,add_zero] at g
  exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr e)
end Chart

end Graviterra.Spring.Network
end

/-! # Helmert coordinates symmetric in all sites except an anchor -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
variable {h : ℝ}

def offset (T : Finset Ω) (h : ℝ) : ℝ := (h-1) / (T.card+1:ℝ)

def axis (T : Finset Ω) (d : Ω) (h : ℝ) (i : Ω) : Ω → ℝ :=
  (Pi.single i 1 : Ω → ℝ) - h • (Pi.single d 1 : Ω → ℝ) + offset T h • (∑ j ∈ insert d T, (Pi.single j 1 : Ω → ℝ))

omit [Fintype Ω] in
theorem axis_on {a : Ω} (ha : a ∈ insert d T) (h : ℝ) (i : Ω) :
    axis T d h i a = (if a = i then 1 else 0) - (if a = d then h else 0) + offset T h := by
  simp [axis,Finset.sum_apply,Pi.single_apply,ha,mul_ite]

omit [Fintype Ω] in
theorem axis_sum (hd : d ∉ T) (hi : a ∈ T) (h : ℝ) :
    ∑ j ∈ insert d T, axis T d h a j = 0 := by
  have e (j) (hj : j ∈ insert d T) := axis_on hj h a
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [hd,hi,offset,Finset.card_insert_of_notMem]
  field_simp
  ring

theorem axis_dot (T : Finset Ω) (d : Ω) (h : ℝ) (i : Ω) (x : Ω → ℝ) :
    axis T d h i ⬝ᵥ x = x i - h * x d + offset T h * (∑ j ∈ insert d T, x j) := by
  rw [axis,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,sum_dotProduct]
  simp

theorem axis_orth (hd : d ∉ T) (hi : a ∈ T) (hj : b ∈ T) (hh : (T.card:ℝ)*h^2+2*h=1) :
    axis T d h a ⬝ᵥ axis T d h b = if a = b then 1 else 0 := by
  have ne : a ≠ d := fun e => hd (e ▸ hi)
  have ne' : d ≠ b := fun e => hd (e.symm ▸ hj)
  rw [axis_dot,axis_sum hd hj,axis_on (Finset.mem_insert_of_mem hi),
    axis_on (Finset.mem_insert_self d T),ite_eq_right ne,ite_eq_right ne',ite_eq_left rfl,offset]
  field_simp
  linear_combination hh

end Chart

def same (S : Finset Ω) (t : ℝ) : Prop := ∀ i ∈ S, B.c i = t

omit [DecidableEq ι] in
theorem edge_axis (hd : d ∉ T) {h t : ℝ} (ht : B.same (insert d T) t) {i : Ω}
    {j : ι} (hj : j ∈ B.edges T) :
    (B.vec j ⬝ᵥ Chart.axis T d h i)^2 =
      if B.l j = i ∨ B.r j = i then t^2 else 0 := by
  obtain ⟨l,r⟩ := B.mem_edges.mp hj
  have dl : B.l j ≠ d := fun e => hd (e ▸ l)
  have dr : B.r j ≠ d := fun e => hd (e ▸ r)
  rw [dot_vec,ht _ (Finset.mem_insert_of_mem l),ht _ (Finset.mem_insert_of_mem r),
    Chart.axis_on (Finset.mem_insert_of_mem l),Chart.axis_on (Finset.mem_insert_of_mem r),
    ite_eq_right dl,ite_eq_right dr]
  have ne := B.apart j
  split_ifs <;> first | (exfalso; tauto) | (exfalso; grind) | ring

theorem star_axis {h t : ℝ} (ht : B.same (insert d T) t) (hd : d ∉ T) {i : Ω} (hi : i ∈ T)
    {j : ι} (hj : j ∈ B.fresh T d) :
    (B.vec j ⬝ᵥ Chart.axis T d h i)^2 =
      t^2 * (if i = B.neighbor d j then (1+h)^2 else h^2) := by
  obtain ⟨ha,he⟩ := B.corner hj
  have dn : B.neighbor d j ≠ d := fun e => hd (e ▸ ha)
  have di : d ≠ i := fun e => hd (e.symm ▸ hi)
  rw [dot_vec]
  rcases he with ⟨p,q⟩|⟨q,p⟩ <;>
    rw [p,q,ht _ (Finset.mem_insert_self _ _),ht _ (Finset.mem_insert_of_mem ha),
      Chart.axis_on (Finset.mem_insert_of_mem ha),Chart.axis_on (Finset.mem_insert_self d T),
      ite_eq_right di,ite_eq_left rfl,ite_eq_right dn] <;>
    by_cases e : i = B.neighbor d j
  all_goals first | (rw [ite_eq_left e,ite_eq_left e.symm]; ring) | (rw [ite_eq_right e,ite_eq_right (Ne.symm e)]; ring)

end Graviterra.Spring.Network
end

/-! # Completeness realizes every symmetric matrix with zero row sums -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] in
theorem lookup (w : ι → ℝ) (S : Finset Ω) (x y : Ω) :
    B.block S w x y = ∑ i ∈ B.edges S, w i * B.vec i x * B.vec i y := by
  rw [block,stiffness,of_apply,edges,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [part,mem_edges]
  split <;> simp

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_away {i : ι} (l : a ≠ B.l i) (r : a ≠ B.r i) : B.vec i a = 0 := by
  simp [vec,point,l,r]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_left (i : ι) : B.vec i (B.l i) = B.c (B.l i) := by
  simp [vec,point,B.apart i]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem vec_right (i : ι) : B.vec i (B.r i) = -B.c (B.r i) := by
  simp [vec,point,(B.apart i).symm]

omit [Fintype Ω] in
theorem lookup_edge (w : ι → ℝ) {i : ι} (hi : i ∈ B.edges S) :
    B.block S w (B.l i) (B.r i) = w i * B.c (B.l i) * -B.c (B.r i) := by
  rw [B.lookup,Finset.sum_eq_single_of_mem i hi,B.vec_left,B.vec_right]
  intro j _ ne
  rcases B.only i j ne with h|h
  · have e := mt B.ends.mpr (not_not.mpr h)
    rw [B.vec_away (not_or.mp e).1 (not_or.mp e).2,mul_zero,zero_mul]
  have e := mt B.ends.mpr (not_not.mpr h)
  rw [B.vec_away (not_or.mp e).1 (not_or.mp e).2,mul_zero]

theorem realize {t : ℝ} (cl : B.Clique S) (eq : B.same S t)
    (A : Matrix Ω Ω ℝ) (sy : ∀ i j, A i j = A j i)
    (away : ∀ i ∉ S, ∀ j, A i j = 0) (zero : ∀ i, ∑ j, A i j = 0) :
    ∃ w, B.block S w = A := by
  let w (i : ι) := -A (B.l i) (B.r i) / t^2
  let K := B.block S w
  have ke {i : ι} (hi : i ∈ B.edges S) : K (B.l i) (B.r i) = A (B.l i) (B.r i) := by
    obtain ⟨l,r⟩ := B.mem_edges.mp hi
    have ne := (B.pos (B.l i)).ne'
    rw [eq _ l] at ne
    unfold K w
    rw [B.lookup_edge _ hi,eq _ l,eq _ r]
    field_simp
  have ks (i j : Ω) : K i j = K j i := by
    simpa [K,block] using (stiffness_selfadjoint B.vec (B.part S w)).apply j i
  have ko (i : Ω) (hi : i ∉ S) (j : Ω) : K i j = 0 := by
    unfold K
    rw [B.lookup]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨l,r⟩ := B.mem_edges.mp hk
    rw [B.vec_away (i := k) (a := i) (fun h => hi (h.symm ▸ l)) (fun h => hi (h.symm ▸ r)),mul_zero,zero_mul]
  have same_off (i j : Ω) (ne : i ≠ j) : K i j = A i j := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := cl i hi j hj ne
        · exact ke (B.mem_edges.mpr ⟨hi,hj⟩)
        rw [ks,sy]
        exact ke (B.mem_edges.mpr ⟨hj,hi⟩)
      rw [ks,sy,ko _ hj,away _ hj]
    rw [ko _ hi,away _ hi]
  have kz (i : Ω) : ∑ j, K i j = 0 := by
    have k : K *ᵥ (fun _ => 1) = 0 := by
      apply B.null
      intro e he
      obtain ⟨l,r⟩ := B.mem_edges.mp he
      rw [B.dot_vec,eq _ l,eq _ r,sub_self]
    simpa [mulVec,dotProduct] using congrFun k i
  refine ⟨w,?_⟩
  ext i j
  by_cases ne : i = j
  · subst j
    have z : ∑ j, (K i j - A i j) = 0 := by rw [Finset.sum_sub_distrib,kz,zero,sub_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ e => by rw [same_off i j e.symm,sub_self])] at z
    exact sub_eq_zero.mp z
  exact same_off i j ne

end Graviterra.Spring.Network
end

/-! # Recovery of all squared axial coordinates from positive powers -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
variable {A : Matrix Ω Ω ℝ} {f : Ω → Ω → ℝ} {u : Ω → ℝ}

def system (T : Finset Ω) (f : Ω → Ω → ℝ) (u : Ω → ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y => ∑ i ∈ T, u i * f i x * f i y

omit [DecidableEq Ω] in
theorem action (x : Ω → ℝ) :
    system T f u *ᵥ x = ∑ i ∈ T, (u i * (f i ⬝ᵥ x)) • f i := by
  funext a
  simp only [mulVec,dotProduct,system,of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem powers (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (u : Ω → ℝ) (x : Ω → ℝ) (n : ℕ) :
    x ⬝ᵥ system T f u ^ (n+1) *ᵥ x =
      ∑ i ∈ T, (x ⬝ᵥ f i)^2 * u i * u i^n := by
  have pow (j : Ω) (hj : j ∈ T) (m : ℕ) :
      system T f u ^ m *ᵥ f j = u j ^ m • f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,action,Finset.sum_eq_single_of_mem j hj]
      · rw [orth j hj j hj,ite_eq_left rfl,mul_one,smul_smul,pow_succ]
      intro i hi he
      rw [orth i hi j hj,ite_eq_right he,mul_zero,zero_smul]
  rw [pow_succ,← mulVec_mulVec,action,mulVec_sum,dotProduct_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mulVec_smul,pow i hi,dotProduct_smul,dotProduct_smul,dotProduct_comm (f i)]
  simp only [smul_eq_mul]
  ring

theorem vandermonde {c : Ω → ℝ} (hu : Function.Injective u)
    (he : ∀ p : Fin (Fintype.card Ω), ∑ i ∈ T, c i * u i ^ (p : ℕ) = 0) :
    ∀ i ∈ T, c i = 0 := by
  let e := Fintype.equivFin Ω
  let d (i : Ω) := if i ∈ T then c i else 0
  have nz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := d ∘ e.symm)
    (hu.comp e.symm.injective) (fun p => by
      have z := he p
      have g := Equiv.sum_comp e.symm (fun i => d i * u i ^ (p : ℕ))
      simp only [d,ite_mul,zero_mul,← Finset.sum_filter] at g
      simpa [d,Function.comp_def,ite_mul,← Finset.sum_filter] using g.trans (by simpa using z))
  intro i hi
  simpa [d,hi] using congrFun nz (e i)

omit [Fintype Ω] in
theorem axis_off {h : ℝ} {i : Ω} (hi : i ∈ T) {x : Ω}
    (hx : x ∉ insert d T) : axis T d h i x = 0 := by
  have ex : x ≠ i := fun e => hx (e.symm ▸ Finset.mem_insert_of_mem hi)
  have dx : x ≠ d := fun e => hx (Finset.mem_insert.mpr (Or.inl e))
  simp [axis,Pi.single_apply,Finset.sum_apply,dx,ex,hx]

end Chart

theorem system_exists {h t : ℝ} (hd : d ∉ T) (cl : B.Clique (insert d T))
    (ht : B.same (insert d T) t) (u : Ω → ℝ) :
    ∃ w, B.block (insert d T) w = Chart.system T (Chart.axis T d h) u := by
  apply B.realize cl ht
  · intro i j
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · intro i hi j
    exact Finset.sum_eq_zero fun k hk => by rw [Chart.axis_off hk hi,mul_zero,zero_mul]
  intro i
  unfold Chart.system
  simp only [of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (insert d T))
    (fun j _ hj => Chart.axis_off hk hj),Chart.axis_sum hd hk,mul_zero]

end Graviterra.Spring.Network
end

/-! # Coordinate tests from a complete diagonal pencil -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def square (f : Ω → Ω → ℝ) (i : Ω) (j : ι) := (B.vec j ⬝ᵥ f i)^2

variable {f : Ω → Ω → ℝ} {u : Ω → ℝ}
theorem test (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (mat : B.block S w = Chart.system T f u) (c : ι → ℝ)
    (eq : ∀ p, ∑ j ∈ B.edges S, c j * B.row S w p j = 0) :
    ∀ i ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j = 0 := by
  let z (i : Ω) := (∑ j ∈ B.edges S, c j * B.square f i j) * u i
  have e (n : Fin (Fintype.card Ω)) : ∑ i ∈ T, z i * u i ^ n.val = 0 := by
    have g := eq n.succ
    simp only [row,reading,Fin.val_succ,mat,Chart.powers orth,Finset.mul_sum] at g
    rw [Finset.sum_comm] at g
    simp only [z,Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) g
    exact Finset.sum_congr rfl fun j _ => by simp only [square,mul_assoc]
  exact fun i hi => (mul_eq_zero.mp (Chart.vandermonde inj e i hi)).resolve_right (nz i)

omit [DecidableEq ι] in
theorem norm_equal {t : ℝ} (ht : B.same S t) {i : ι} (hi : i ∈ B.edges S) :
    B.vec i ⬝ᵥ B.vec i = 2*t^2 := by
  obtain ⟨l,r⟩ := B.mem_edges.mp hi
  rw [dot_vec,vec_left,vec_right,ht _ l,ht _ r]
  ring

theorem extract {t : ℝ} (ht : B.same S t) (tn : t ≠ 0)
    (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (mat : B.block S w = Chart.system T f u) {c : ι → ℝ}
    (eq : ∀ p q, ∑ i ∈ B.edges S, c i * B.row S w p i * B.row S w q i = 0) :
    (∀ i ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j * (B.square f i j - t^2) = 0) ∧
      (∀ i ∈ T, ∀ k ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j * B.square f k j = 0) := by
  have mix (p : Depth Ω) (i : Ω) (hi : i ∈ T) :
      ∑ j ∈ B.edges S, c j * B.square f i j * B.row S w p j = 0 := by
    simp_rw [mul_right_comm (c _) (B.square _ _ _)]
    exact B.test orth inj nz mat (fun j => c j * B.row S w p j) (eq p) i hi
  have both := fun i hi => B.test orth inj nz mat (fun j => c j * B.square f i j)
    (fun p => mix p i hi)
  refine ⟨fun i hi => ?_,both⟩
  have e : (∑ j ∈ B.edges S, c j * B.square f i j) * (2*t^2) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (mix 0 i hi)
    rw [row,reading,Fin.val_zero,pow_zero,one_mulVec,B.norm_equal ht hj]
  have g := (mul_eq_zero.mp e).resolve_right (by positivity)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,both i hi i hi,g,zero_mul,
    sub_self]

end Graviterra.Spring.Network
end

/-! # A fourth-rank certificate for every equal-mass clique -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Chart

theorem star_free {h t : ℝ} {c : ι → ℝ} (hd : d ∉ T) (ht : B.same (insert d T) t)
    (tn : t ≠ 0) (e : Chart.diag h ≠ rest h)
    (ne : Chart.diag h - rest h + (T.card:ℝ)*rest h ≠ 0)
    (eq : ∀ i ∈ T, ∑ j ∈ B.edges (insert d T), c j * B.square (axis T d h) i j *
      (B.square (axis T d h) i j - t^2) = 0) :
    ∀ j ∈ B.fresh T d, c j = 0 := by
  have z (i : Ω) (hi : i ∈ T) :
      ∑ a ∈ T, B.lift T d c a * (if i = a then Chart.diag h else rest h) = 0 := by
    rw [B.lift_sum]
    apply (mul_eq_zero.mp (show
      (∑ j ∈ B.fresh T d, c j * (if i = B.neighbor d j then Chart.diag h else rest h)) * t^4 = 0
      from ?_)).resolve_right (pow_ne_zero _ tn)
    rw [Finset.sum_mul]
    have g := eq i hi
    rw [B.decompose,Finset.sum_eq_zero (s := B.edges T) (fun j hj => by
      rw [square,B.edge_axis hd ht hj]
      split <;> ring),add_zero] at g
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) g
    rw [square,B.star_axis ht hd hi hj]
    unfold Chart.diag rest
    split <;> ring
  intro j hj
  rw [← B.lift_at hj c]
  exact Chart.solve e ne z _ (B.corner hj).1

theorem other_free {h t : ℝ} {c : ι → ℝ} (hd : d ∉ T) (ht : B.same (insert d T) t)
    (tn : t ≠ 0) (z : ∀ j ∈ B.fresh T d, c j = 0)
    (eq : ∀ i ∈ T, ∀ k ∈ T, ∑ j ∈ B.edges (insert d T),
      c j * B.square (axis T d h) i j * B.square (axis T d h) k j = 0) :
    ∀ j ∈ B.edges T, c j = 0 := by
  intro j hj
  obtain ⟨l,r⟩ := B.mem_edges.mp hj
  have e := eq _ l _ r
  rw [B.decompose,Finset.sum_eq_zero (s := B.fresh T d)
    (fun k hk => by rw [z k hk,zero_mul,zero_mul]),zero_add,
    Finset.sum_eq_single_of_mem j hj] at e
  · rw [square,square,B.edge_axis hd ht hj,B.edge_axis hd ht hj,
      ite_eq_left (Or.inl rfl),ite_eq_left (Or.inr rfl)] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ tn))).resolve_right
      (pow_ne_zero _ tn)
  intro k hk ne
  rw [square,square,B.edge_axis hd ht hk,B.edge_axis hd ht hk]
  rcases B.only j k ne with hl|hr
  · have ep := not_or.mp (mt B.ends.mpr (not_not.mpr hl))
    simp [Ne.symm ep.1,Ne.symm ep.2]
  have ep := not_or.mp (mt B.ends.mpr (not_not.mpr hr))
  simp [Ne.symm ep.1,Ne.symm ep.2]

theorem equal_clique {t : ℝ} (hd : d ∉ T) (cl : B.Clique (insert d T))
    (ht : B.same (insert d T) t) : Often fun w => B.Pairs (insert d T) w := by
  obtain ⟨h,eh,ee,ne⟩ := Chart.exists_chart T.card
  let u (i : Ω) := ((Fintype.equivFin Ω i).val:ℝ)+1
  have inj : Function.Injective u := by
    intro i j h
    apply (Fintype.equivFin Ω).injective
    apply Fin.ext
    unfold u at h
    exact_mod_cast add_right_cancel h
  have nz : ∀ i, u i ≠ 0 := by intro i; unfold u; positivity
  have tn : t ≠ 0 := (ht d (Finset.mem_insert_self _ _)) ▸ (B.pos d).ne'
  obtain ⟨w,mat⟩ := B.system_exists (h := h) hd cl ht u
  apply B.often_pairs (w := w)
  intro c eq
  have orth := fun i hi j hj => axis_orth (a := i) (b := j) hd hi hj eh
  obtain ⟨e,f⟩ := B.extract ht tn orth inj nz mat eq
  have z := B.star_free hd ht tn ee ne e
  intro j hj
  by_cases old : j ∈ B.edges T
  · exact B.other_free hd ht tn z f j old
  exact z j (Finset.mem_sdiff.mpr ⟨hj,old⟩)

end Graviterra.Spring.Network
end

/-! # Closing the graph induction for every connected simple graph -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

omit [Fintype Ω] [DecidableEq ι] in
theorem rare (hs : B.Joined S) (h : ¬B.Clique S) :
    ∃ T, ∃ d ∉ T, S = insert d T ∧ B.Joined T ∧ ∃ a ∈ T, ¬B.Adj d a := by
  unfold Clique at h
  push Not at h
  obtain ⟨x,hx,y,hy,ne,gap⟩ := h
  by_cases c : ∃ z ∈ S, ∀ b ∈ S, z ≠ b → B.Adj z b
  · obtain ⟨z,hz,center⟩ := c
    have nx : z ≠ x := by
      rintro rfl
      exact gap (center _ hy ne)
    exact ⟨S.erase x,x,Finset.notMem_erase _ _,(Finset.insert_erase hx).symm,
      B.center (Finset.mem_erase.mpr ⟨nx,hz⟩) (fun b hb => center b (Finset.mem_of_mem_erase hb)),
      y,Finset.mem_erase.mpr ⟨ne.symm,hy⟩,gap⟩
  push Not at c
  obtain ⟨U,d,hd,rfl,hu,_⟩ := B.drop hs hx hy ne.symm
  obtain ⟨a,ha,nd,na⟩ := c d (Finset.mem_insert_self _ _)
  exact ⟨U,d,hd,rfl,hu,a,(Finset.mem_insert.mp ha).resolve_left nd.symm,na⟩

theorem weighted_clique (cl : B.Clique S) (ha : a ∈ S) (hb : b ∈ S)
    (ne : B.mass a ≠ B.mass b)
    (ih : ∀ T ⊂ S, B.Joined T → Often fun w => B.Pairs T w) :
    Often fun w => B.Pairs S w := by
  have ab : a ≠ b := ne ∘ congrArg B.mass
  have step (d : Ω) (hd : d ∈ S)
      (s : Often fun w => B.Sites (S.erase d) w (fun _ => 1)) :
      Often fun w => B.Pairs S w := by
    have he : B.Clique (S.erase d) :=
      fun i hi j hj => cl i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    have hj := B.clique_join he
    have h := B.attach hj (Finset.notMem_erase d S) (r := fun _ => 1) (Or.inl fun _ => rfl)
      (ih _ (Finset.erase_ssubset hd) hj) s
    rwa [Finset.insert_erase hd] at h
  by_cases h : ∃ d ∈ S, d ≠ a ∧ d ≠ b
  · obtain ⟨d,hd,da,db⟩ := h
    apply step d hd
    exact B.unequal (fun i hi j hj => cl i (Finset.mem_of_mem_erase hi) j
      (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mpr ⟨da.symm,ha⟩)
      (Finset.mem_erase.mpr ⟨db.symm,hb⟩) ne
  push Not at h
  have e : S.erase a = {b} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_erase.mpr ⟨ab.symm,hb⟩,fun d hd =>
      h d (Finset.mem_of_mem_erase hd) (Finset.mem_erase.mp hd).1⟩
  apply step a ha
  rw [e]
  exact B.singleton_sites _

theorem all_pairs (hs : B.Joined S) : Often fun w => B.Pairs S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases cl : B.Clique S
    · by_cases ne : ∃ a ∈ S, ∃ b ∈ S, B.mass a ≠ B.mass b
      · obtain ⟨a,ha,b,hb,h⟩ := ne
        exact B.weighted_clique cl ha hb h ih
      push Not at ne
      rcases S.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
      · apply B.often_pairs (w := fun _ => 1)
        intro c _ j hj
        simp at hj
      have ht : B.same S (B.c d) := by
        intro j hj
        have e : B.c j ^ 2 = B.c d ^ 2 := inv_injective (ne j hj d hd)
        nlinarith [B.pos j,B.pos d]
      have eq := Finset.insert_erase hd
      rw [← eq] at cl ht ⊢
      exact B.equal_clique (Finset.notMem_erase _ _) cl ht
    obtain ⟨T,d,hd,rfl,hj,a,ha,gap⟩ := B.rare hs cl
    exact B.attach_proper hj hd ha gap (ih T (Finset.ssubset_insert hd) hj)

end Graviterra.Spring.Network
end
