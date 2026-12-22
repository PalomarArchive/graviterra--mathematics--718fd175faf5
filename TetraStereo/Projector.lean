module

public import TetraStereo.Incidence

@[expose] public section

/-! # Connected induced subgraphs in a fixed coordinate space -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def point (a : Ω) : Ω → ℝ := Pi.single a (B.c a)

def vec (i : ι) := B.point (B.l i) - B.point (B.r i)

def edges (S : Finset Ω) := Finset.univ.filter (fun i => B.l i ∈ S ∧ B.r i ∈ S)

def Joined (S : Finset Ω) : Prop :=
  ∀ x : Ω → ℝ, (∀ i ∈ B.edges S, x (B.l i) = x (B.r i)) → ∀ a ∈ S, ∀ b ∈ S, x a = x b

def Adj (a b : Ω) : Prop :=
  ∃ i, (B.l i = a ∧ B.r i = b) ∨ (B.r i = a ∧ B.l i = b)

def Clique (S : Finset Ω) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B.Adj a b

omit [Fintype Ω] [DecidableEq ι] in
@[simp] theorem mem_edges {i : ι} : i ∈ B.edges S ↔ B.l i ∈ S ∧ B.r i ∈ S := by
  simp [edges]

omit [Fintype Ω] [DecidableEq ι] in
theorem edge_sub (h : S ⊆ T) : B.edges S ⊆ B.edges T := by
  intro i hi
  rw [mem_edges] at *
  exact ⟨h hi.1,h hi.2⟩

def part (S : Finset Ω) (w : ι → ℝ) (i : ι) := if i ∈ B.edges S then w i else 0

def block (S : Finset Ω) (w : ι → ℝ) := stiffness B.vec (B.part S w)

omit [Fintype Ω] in
theorem block_reduce (h : S ⊆ T) (w : ι → ℝ) :
    B.block T (B.part S w) = B.block S w := by
  have e : B.part T (B.part S w) = B.part S w := by
    funext i
    by_cases hi : i ∈ B.edges S
    · rw [part,ite_eq_left (B.edge_sub h hi)]
    · simp [part,hi]
  rw [block,block,e]

theorem block_apply (S : Finset Ω) (w : ι → ℝ) (x : Ω → ℝ) :
    B.block S w *ᵥ x = ∑ i ∈ B.edges S, (w i * (B.vec i ⬝ᵥ x)) • B.vec i := by
  rw [block,stiffness_apply,edges,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [part,mem_edges]
  split <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem dot_point (a : Ω) (x : Ω → ℝ) : B.point a ⬝ᵥ x = B.c a * x a := by
  simp [point]

omit [Fintype ι] [DecidableEq ι] in
theorem dot_vec (i : ι) (x : Ω → ℝ) :
    B.vec i ⬝ᵥ x = B.c (B.l i) * x (B.l i) - B.c (B.r i) * x (B.r i) := by
  rw [vec,sub_dotProduct,dot_point,dot_point]

theorem null (x : Ω → ℝ) (h : ∀ i ∈ B.edges S, B.vec i ⬝ᵥ x = 0) :
    B.block S w *ᵥ x = 0 := by
  rw [block_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero,zero_smul]

theorem off (h : a ∉ S) : B.block S w *ᵥ B.point a = 0 := by
  apply B.null
  intro i hi
  obtain ⟨l,r⟩ := (B.mem_edges.mp hi)
  have hl : B.l i ≠ a := fun he => h (he ▸ l)
  have hr : B.r i ≠ a := fun he => h (he ▸ r)
  rw [dot_vec]
  simp [point,hl,hr]

theorem power_symm (S : Finset Ω) (w : ι → ℝ) (n : ℕ) (x y : Ω → ℝ) :
    x ⬝ᵥ B.block S w ^ n *ᵥ y = y ⬝ᵥ B.block S w ^ n *ᵥ x := by
  have hs := (stiffness_selfadjoint B.vec (B.part S w)).pow n
  have he : (B.block S w ^ n)ᵀ = B.block S w ^ n := by
    simpa only [conjTranspose_eq_transpose_of_trivial,block] using hs.eq
  rw [dotProduct_mulVec,← mulVec_transpose,he,dotProduct_comm]

end Graviterra.Spring.Network
end

/-! # Algebraic rank tests on subsets of edges or vertices -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Set
variable {κ D : Type} [Fintype κ]

def Often (P : (ι → ℝ) → Prop) : Prop :=
  ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧ ∀ w, MvPolynomial.eval w p ≠ 0 → P w

variable {P Q : (ι → ℝ) → Prop}

omit [Fintype ι] [DecidableEq ι] in
theorem Often.and (p : Often P) (q : Often Q) : Often fun w => P w ∧ Q w := by
  obtain ⟨f,hf,p⟩ := p
  obtain ⟨g,hg,q⟩ := q
  refine ⟨f*g,mul_ne_zero hf hg,fun w h => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨p w h.1,q w h.2⟩

omit [DecidableEq ι] in
theorem Often.pick (p : Often P) : ∃ w, (∀ i, 0 < w i) ∧ P w := by
  obtain ⟨f,hf,p⟩ := p
  have op : IsOpen (⋂ i, {x : ι → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨w,hw,he⟩ := (generic_poly hf).inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  exact ⟨w,mem_iInter.mp hw,p w he⟩

def Columns (A : Finset D) (R : κ → D → ℝ) : Prop :=
  ∀ c : D → ℝ, (∀ p, ∑ i ∈ A, c i * R p i = 0) → ∀ i ∈ A, c i = 0

omit [Fintype ι] [DecidableEq ι] in
theorem often_rank (A : Finset D) (R : (ι → ℝ) → κ → D → ℝ)
    (pol : ∀ k i, ∃ f : MvPolynomial ι ℝ, ∀ z, MvPolynomial.eval z f = R z k i)
    (hr : Columns A (R w)) : Often fun z => Columns A (R z) := by
  classical
  choose f hf using pol
  let M : Matrix κ A (MvPolynomial ι ℝ) := Matrix.of fun k i => f k i
  let N (z : ι → ℝ) := M.map (MvPolynomial.eval z)
  let p := (Mᵀ * M).det
  have eq (z : ι → ℝ) : MvPolynomial.eval z p = ((N z)ᵀ * N z).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext
    simp [N,Matrix.mul_apply]
  have col (z : ι → ℝ) (k : κ) (c : D → ℝ) :
      (N z *ᵥ (fun i : A => c i)) k = ∑ i ∈ A, c i * R z k i := by
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp [N,M,hf,mul_comm]
  have nz : MvPolynomial.eval w p ≠ 0 := by
    rw [eq]
    intro h
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [← mulVec_mulVec,mulVec_transpose] at he
    have hz : N w *ᵥ v = 0 := by
      rw [← dotProduct_self_eq_zero,dotProduct_mulVec,he,zero_dotProduct]
    let c (i : D) := if hi : i ∈ A then v ⟨i,hi⟩ else 0
    have ec : (fun i : A => c i) = v := funext fun i => by simp [c,i.property]
    have hn := hr c fun k => by rw [← col,ec,hz]; rfl
    exact hv (funext fun i => (congrFun ec i).symm.trans (hn i i.property))
  refine ⟨p,fun ep => nz (by rw [ep,map_zero]),?_⟩
  intro z hp c hc i hi
  have hn : N z *ᵥ (fun j : A => c j) = 0 := funext fun k => (col z k c).trans (hc k)
  by_contra he
  apply hp
  rw [eq]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨_,fun e => he (congrFun e (⟨i,hi⟩ : A)),
    by rw [← mulVec_mulVec,hn,mulVec_zero]⟩

def reading (S : Finset Ω) (w : ι → ℝ) (n : ℕ) (v : Ω → ℝ) :=
  v ⬝ᵥ B.block S w ^ n *ᵥ v

theorem read_poly (S : Finset Ω) (n : ℕ) (v : Ω → ℝ) :
    ∃ f : MvPolynomial ι ℝ, ∀ w, MvPolynomial.eval w f = B.reading S w n v := by
  let M := stiffness (fun i j => MvPolynomial.C (B.vec i j))
    (fun i => if i ∈ B.edges S then MvPolynomial.X i else 0)
  refine ⟨(fun j => MvPolynomial.C (v j)) ⬝ᵥ M^n *ᵥ (fun j => MvPolynomial.C (v j)),?_⟩
  intro z
  have h : (M^n).map (MvPolynomial.eval z) = B.block S z ^ n := by
    rw [Matrix.map_pow,map_stiffness]
    unfold block part
    simp [apply_ite (MvPolynomial.eval z)]
  have e (x y : Ω) := congrArg (fun A : Matrix Ω Ω ℝ => A x y) h
  simp only [map_apply] at e
  simp [reading,dotProduct,mulVec,e]

end Graviterra.Spring.Network
end

/-! # A finite polynomial extracting the kernel component -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

omit [Fintype ι] [DecidableEq ι] in
theorem eigen_read {M : Matrix Ω Ω ℝ} (q : ℝ[X]) (x : Ω → ℝ) (r : ℝ)
    (hx : M *ᵥ x = r • x) :
    Polynomial.aeval M q *ᵥ x = q.eval r • x := by
  have pow (n : ℕ) : M ^ n *ᵥ x = r ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,hx,smul_smul,pow_succ]
  rw [aeval_eq_sum_range,← coe_aeval_eq_eval,aeval_eq_sum_range,sum_mulVec,Finset.sum_smul]
  simp only [smul_mulVec,pow,smul_smul,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem kernel_polynomial {M : Matrix Ω Ω ℝ} (hm : M.IsHermitian) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card Ω ∧ q.eval 0 ≠ 0 ∧
      ∀ x, M *ᵥ (Polynomial.aeval M q *ᵥ x) = 0 := by
  let f (i : Ω) : ℝ[X] := if hm.eigenvalues i = 0 then 1 else X - C (hm.eigenvalues i)
  let q := ∏ i, f i
  refine ⟨q,(natDegree_prod_le _ _).trans ?_,?_,?_⟩
  · have h (i : Ω) (_ : i ∈ Finset.univ) : (f i).natDegree ≤ 1 := by
      unfold f
      split <;> simp
    simpa using Finset.sum_le_sum h
  · unfold q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold f
    split <;> simp_all
  intro x
  let b := hm.eigenvectorBasis
  have he (i : Ω) : M *ᵥ (Polynomial.aeval M q *ᵥ ⇑(b i)) = 0 := by
    have e := hm.mulVec_eigenvectorBasis i
    rw [eigen_read q _ _ e,mulVec_smul,e]
    by_cases h : hm.eigenvalues i = 0
    · rw [h,zero_smul,smul_zero]
    have z : q.eval (hm.eigenvalues i) = 0 := by
      unfold q
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,h])
    rw [z,zero_smul]
  have hv := congrArg (WithLp.linearEquiv 2 ℝ (Ω → ℝ)) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simp only [map_sum,map_smul] at hv
  change x = ∑ i, _ • ⇑(b i) at hv
  rw [hv]
  simp only [mulVec_sum,mulVec_smul,he,smul_zero,Finset.sum_const_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem residual {M : Matrix Ω Ω ℝ} (q : ℝ[X]) (x : Ω → ℝ) (hx : M *ᵥ x = 0) :
    Polynomial.aeval M q *ᵥ x = q.eval 0 • x :=
  eigen_read q x 0 (by rw [hx,zero_smul])

theorem sym_eval (S : Finset Ω) (w : ι → ℝ) (q : ℝ[X]) (x y : Ω → ℝ) :
    x ⬝ᵥ Polynomial.aeval (B.block S w) q *ᵥ y =
    y ⬝ᵥ Polynomial.aeval (B.block S w) q *ᵥ x := by
  rw [aeval_eq_sum_range]
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [B.power_symm S w i x y]

end Graviterra.Spring.Network
end

/-! # Site and edge readings of the translation projector -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Graviterra.Spring.Network
open Matrix
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Polynomial

def mass (v : Ω) : ℝ := (B.c v ^ 2)⁻¹

def total (S : Finset Ω) : ℝ := ∑ a ∈ S, B.mass a

def travel (S : Finset Ω) : Ω → ℝ := ∑ a ∈ S, B.mass a • B.point a

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq Ω] in
theorem mass_pos (v : Ω) : 0 < B.mass v := inv_pos.mpr (pow_pos (B.pos v) _)

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq Ω] in
theorem total_pos (h : S.Nonempty) : 0 < B.total S :=
  Finset.sum_pos (fun i _ => B.mass_pos i) h

omit [Fintype ι] [DecidableEq ι] in
theorem self (i : Ω) : B.point i ⬝ᵥ B.point i = B.c i ^ 2 := by
  rw [dot_point]
  simp [point,sq]

omit [Fintype ι] [DecidableEq ι] in
theorem distinct {i j : Ω} (h : i ≠ j) : B.point i ⬝ᵥ B.point j = 0 := by
  rw [dot_point]
  simp [point,h]

omit [Fintype ι] [DecidableEq ι] in
theorem read_travel (ha : a ∈ S) : B.point a ⬝ᵥ B.travel S = 1 := by
  rw [travel,dotProduct_sum,Finset.sum_eq_single_of_mem a ha,dotProduct_smul,self,smul_eq_mul]
  · exact inv_mul_cancel₀ (pow_ne_zero _ (B.pos _).ne')
  intro i _ hi
  rw [dotProduct_smul,distinct B hi.symm,smul_zero]

theorem drift (S : Finset Ω) (w : ι → ℝ) : B.block S w *ᵥ B.travel S = 0 := by
  apply B.null
  intro i hi
  obtain ⟨l,r⟩ := B.mem_edges.mp hi
  rw [vec,sub_dotProduct,B.read_travel l,B.read_travel r,sub_self]

theorem shape (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    {x : Ω → ℝ} (hz : B.block S w *ᵥ x = 0) (ha : a ∈ S) (hb : b ∈ S) :
    B.point a ⬝ᵥ x = B.point b ⬝ᵥ x := by
  have e : ∑ i ∈ B.edges S, w i * (B.vec i ⬝ᵥ x)^2 = 0 := by
    refine Eq.trans (b := x ⬝ᵥ B.block S w *ᵥ x) ?_ (by rw [hz,dotProduct_zero])
    rw [block_apply,dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul,dotProduct_comm x,smul_eq_mul]
    ring
  refine hs (fun v => B.point v ⬝ᵥ x) ?_ a ha b hb
  intro i hi
  have e' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _))).mp e i hi
  have z := sq_eq_zero_iff.mp ((mul_eq_zero.mp e').resolve_left (hw i).ne')
  rwa [vec,sub_dotProduct,sub_eq_zero] at z

theorem site_diag (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    (q : ℝ[X]) (hq : ∀ x, B.block S w *ᵥ (aeval (B.block S w) q *ᵥ x) = 0)
    (ha : a ∈ S) :
    B.point a ⬝ᵥ aeval (B.block S w) q *ᵥ B.point a =
      q.eval 0 * (B.total S)⁻¹ := by
  rw [← div_eq_mul_inv,eq_div_iff (B.total_pos ⟨a,ha⟩).ne',mul_comm]
  calc
    _ = B.travel S ⬝ᵥ aeval (B.block S w) q *ᵥ B.point a := by
      rw [travel,total,sum_dotProduct,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by
        rw [smul_dotProduct,smul_eq_mul,B.shape hs hw (hq _) hi ha]
    _ = _ := by
      rw [B.sym_eval,residual q _ (B.drift _ _),dotProduct_smul,B.read_travel ha,smul_eq_mul,mul_one]

theorem projected_edge (hs : B.Joined S) (hw : ∀ i, 0 < w i)
    (q : ℝ[X]) (hq : ∀ x, B.block S w *ᵥ (aeval (B.block S w) q *ᵥ x) = 0)
    (ha : a ∈ S) (hd : d ∉ S) :
    (B.point a - B.point d) ⬝ᵥ aeval (B.block S w) q *ᵥ (B.point a - B.point d) =
      q.eval 0 * ((B.total S)⁻¹ + B.c d ^ 2) := by
  have h : d ≠ a := fun e => hd (e.symm ▸ ha)
  rw [sub_dotProduct,mulVec_sub,dotProduct_sub,dotProduct_sub,
    B.site_diag hs hw q hq ha,B.sym_eval _ _ q (B.point d) (B.point a),
    residual _ _ (B.off hd),dotProduct_smul,dotProduct_smul,B.distinct h.symm,B.self,
    smul_eq_mul,smul_eq_mul]
  ring

end Graviterra.Spring.Network
end
