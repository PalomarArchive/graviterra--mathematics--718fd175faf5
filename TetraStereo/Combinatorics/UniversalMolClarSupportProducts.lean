module

public import TetraStereo.Combinatorics.UniversalMolClarSupportResidual

@[expose] public section

/-! # From admissible words to the span of dimer products

A dimer product starts at the scalar one and attaches one unnormalized
two-spin singlet on each edge of a perfect matching. The span is over
the complex numbers. The inverse implication uses only 2-degeneracy
and the collective flip equation, with no assumptions on the phases.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
  {i a : V} {p : V → V} {f : Spin V → ℂ} {x : Spin V}

def mend (i a : V) (p : V → V) (j : V) :=
  if j = i then a else if j = a then i else p j

@[simp] theorem mend_first (i a : V) (p : V → V) : mend i a p i = a := ite_eq_left rfl
@[simp] theorem mend_second (d : i ≠ a) (p : V → V) : mend i a p a = i := by
  simp [mend,d.symm]
theorem mend_rest {j : V} (m : j ∈ cut S i a) (p : V → V) : mend i a p j = p j := by
  obtain ⟨ja,ji,_⟩ := mem_cut.mp m
  simp [mend,ji,ja]

theorem Covers.mend (h : Covers E (cut S i a) p)
    (hi : i ∈ S) (ha : a ∈ S) (e : Link E i a) :
    Covers E S (mend i a p) := by
  intro j hj
  by_cases ji : j = i
  · subst j
    rw [mend_first,mend_second e.1]
    exact ⟨ha,e,rfl⟩
  by_cases ja : j = a
  · subst j
    rw [mend_second e.1,mend_first]
    exact ⟨hi,e.symm,rfl⟩
  have m := mem_cut.mpr ⟨ja,ji,hj⟩
  obtain ⟨t,l,r⟩ := h j m
  rw [mend_rest m,mend_rest t]
  exact ⟨(mem_cut.mp t).2.2,l,r⟩

theorem fits_mend (hi : i ∈ S) (d : i ≠ a) :
    Fits S (mend i a p) x ↔ x i ≠ x a ∧ Fits (cut S i a) p x := by
  constructor
  · intro h
    refine ⟨by simpa using h i hi,fun j hj => ?_⟩
    have t := h j (mem_cut.mp hj).2.2
    rwa [mend_rest hj] at t
  · rintro ⟨ne,h⟩ j hj
    by_cases ji : j = i
    · simpa [ji] using ne
    by_cases ja : j = a
    · simpa [ja,mend_second d] using ne.symm
    have m := mem_cut.mpr ⟨ja,ji,hj⟩
    rw [mend_rest m]
    exact h j m

inductive Product (E : V → V → Prop) : Finset V → (Spin V → ℂ) → Prop
  | nil : Product E ∅ (fun _ => 1)
  | step {S : Finset V} {i a : V} {f : Spin V → ℂ} (hi : i ∈ S) (ha : a ∈ S)
      (e : Link E i a) (rest : Product E (cut S i a) f) : Product E S (attach i a f)

/-- The state space on S, retaining the spectator coordinates outside S. -/
def span (E : V → V → Prop) (S : Finset V) :=
  Submodule.span ℂ {f | Product E S f}

theorem member_attach (hi : i ∈ S) (ha : a ∈ S) (e : Link E i a)
    (h : f ∈ span E (cut S i a)) : attach i a f ∈ span E S := by
  unfold span at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Product.step hi ha e hx)
  | zero =>
    rw [show attach i a 0 = 0 by funext x;simp [attach]]
    exact Submodule.zero_mem _
  | add x y _ _ u v =>
    rw [show attach i a (x+y) = attach i a x + attach i a y by funext z;simp [attach,mul_add]]
    exact Submodule.add_mem _ u v
  | smul c x _ u =>
    rw [show attach i a (c • x) = c • attach i a x by funext z;simp [attach,mul_left_comm]]
    exact Submodule.smul_mem _ _ u

theorem Config.member (h : Config E S f) (d : TwoDegenerate E) : f ∈ span E S := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases m : S.Nonempty
    · obtain ⟨i,hi,le⟩ := d S m
      by_cases z : f = 0
      · rw [z]
        exact Submodule.zero_mem _
      obtain ⟨x,n⟩ := Function.ne_iff.mp z
      obtain ⟨p,hp,_⟩ := h.support x n
      obtain ⟨ma,l,_⟩ := hp i hi
      have ha := mem_neighbours.mpr ⟨ma,l⟩
      by_cases only : ∀ j ∈ neighbours E S i, j = p i
      · obtain ⟨g,u,eq⟩ := h.one hi ha only
        rw [eq]
        exact member_attach hi ma l (ih _ (cut_lt hi _) u)
      push Not at only
      obtain ⟨b,hb,ab⟩ := only
      obtain ⟨mb,r⟩ := mem_neighbours.mp hb
      obtain ⟨g,k,u,v,eq⟩ := h.two hi ha hb ab.symm (few le ha hb ab.symm)
      rw [eq]
      exact Submodule.add_mem _ (member_attach hi ma l (ih _ (cut_lt hi _) u))
        (member_attach hi mb r (ih _ (cut_lt hi _) v))
    · have empty := not_nonempty_iff_eq_empty.mp m
      subst S
      let x : Spin V := fun _ => false
      have eq : f = f x • (fun _ : Spin V => (1:ℂ)) := by
        funext y
        simpa using h.uses y x (by simp)
      exact eq.symm ▸ Submodule.smul_mem (span E ∅) (f x)
        (Submodule.subset_span (Product.nil (E := E)))

theorem Product.matching (h : Product E S f) :
    ∃ p, Covers E S p ∧ ∀ x, f x ≠ 0 ↔ Fits S p x := by
  induction h with
  | nil =>
    exact ⟨id,fun _ k => (notMem_empty _ k).elim,fun _ => by simp [Fits]⟩
  | @step S i a f hi ha e _ ih =>
    obtain ⟨p,hp,t⟩ := ih
    refine ⟨mend i a p,hp.mend hi ha e,fun x => ?_⟩
    rw [fits_mend hi e.1,← t]
    have nz : parity (x i) ≠ 0 := by cases x i <;> simp [parity]
    by_cases u : x i = x a <;> simp [attach,bracket,u,nz]

theorem Product.uses (h : Product E S f) : Uses S f := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | @step S i a f hi ha _ _ ih =>
    intro x y e
    rw [attach,attach,e i hi,e a ha,ih x y (fun j hj => e j (mem_cut.mp hj).2.2)]

theorem Product.support (h : Product E S f) : Supported E S f := by
  obtain ⟨p,hp,t⟩ := h.matching
  exact fun x n => ⟨p,hp,(t x).mp n⟩

theorem Product.zero (h : Product E S f) : collective S f = 0 := by
  induction h with
  | nil => funext x;simp [collective]
  | step hi ha e g ih =>
    rw [collective_attach hi ha e.1 g.uses,ih]
    funext x
    simp [attach]

theorem member_support (h : f ∈ span E S) : Supported E S f := by
  unfold span at h
  induction h using Submodule.span_induction with
  | mem _ a => exact Product.support a
  | zero => exact fun _ n => (n rfl).elim
  | add f g _ _ u v =>
    intro x n
    by_cases m : f x = 0
    · exact v x (by simpa [m] using n)
    exact u x m
  | smul _ _ _ u => exact fun x n => u x (right_ne_zero_of_mul n)

theorem member_zero (h : f ∈ span E S) : collective S f = 0 := by
  unfold span at h
  induction h using Submodule.span_induction with
  | mem _ a => exact Product.zero a
  | zero => funext x;simp [collective]
  | add f g _ _ u v =>
    rw [show collective S (f+g) = collective S f + collective S g by
      funext x;simp [collective,sum_add_distrib],u,v,add_zero]
  | smul c f _ u =>
    rw [show collective S (c • f) = c • collective S f by
      funext x;simp [collective,mul_sum],u,smul_zero]

theorem support_iff [Fintype V] (d : TwoDegenerate E) :
    f ∈ span E univ ↔ Supported E univ f ∧ collective univ f = 0 := by
  constructor
  · intro h
    exact ⟨member_support h,member_zero h⟩
  · rintro ⟨s,z⟩
    have u : Uses univ f := fun x y e => congrArg f (funext fun j => e j (mem_univ _))
    exact Config.member ⟨u,s,z⟩ d

assert_kernel_only Config.member
assert_kernel_only Product.matching
assert_kernel_only support_iff
end
end TetraStereo.Clar.Support
