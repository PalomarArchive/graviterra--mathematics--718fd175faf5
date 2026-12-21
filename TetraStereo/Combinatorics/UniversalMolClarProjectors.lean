module

public import TetraStereo.Combinatorics.UniversalMolClarTensor

@[expose] public section

/-! # From local slices to the full tensor subspace

The projection onto a tensor code is the product of the commuting
individual projections. This proof also treats the empty tensor
product, needed when a Clar cover has no frozen dimers.
-/
namespace TetraStereo.Clar.Quantum
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {H L T W J : Type*} [Fintype H] [Fintype L] [Fintype T]
  [Fintype J] [DecidableEq J] {r : ℕ}

omit [Fintype T] in
theorem lift_twice (V : Code L H) (U : Code H T) (a : L → ℂ) :
    lift U (lift V a) = lift (compose V U) a := by
  funext x
  exact congrFun (congrFun (encode_twice V U (vector a)) x) 0

omit [Fintype L] in
theorem compose_assoc (V : Code L H) (U : Code H T) (R : Code T W) :
    compose (compose V U) R = compose V (compose U R) := by
  funext i
  exact lift_twice U R (V i)

omit [Fintype H] in
theorem left_id (V : Code L H) : compose eye V = V := by
  funext i j
  simp [compose,lift,eye]

omit [Fintype L] in
theorem right_id (V : Code L H) : compose V eye = V := by
  funext i
  exact lift_eye (V i)

def projection (V : Code L H) (c : ℂ) := compose (decode V c) V

variable {V : Code L H} {c : ℂ}

theorem proj_code (o : Ortho V c) : compose V (projection V c) = V := by
  rw [projection,← compose_assoc,inverse o,left_id]

theorem fixed (o : Ortho V c) (v : H → ℂ) :
    InCode V v ↔ lift (projection V c) v = v := by
  rw [projection,← lift_twice]
  exact ⟨rebuild o,fun e => ⟨_,e.symm⟩⟩

def Supported (V : Code L H) (A : Ens H r) := ∀ i, InCode V (ket A i)
omit [Fintype H] in
theorem supported_iff (A : Ens H r) :
    Supported V A ↔ ∃ b, A = encode V b := by
  constructor
  · intro h
    unfold Supported InCode at h
    choose a ha using h
    refine ⟨fun x j => a j x,?_⟩
    funext x j
    exact congrFun (ha j) x
  · rintro ⟨b,rfl⟩ j
    exact ⟨ket b j,rfl⟩

def insertAt (j : J) (M : Obs H) := tens (fun i => if i = j then M else eye)
abbrev Rest (j : J) (H : Type*) := {i : J // i ≠ j} → H
def joinAt (j : J) (x : H) (z : Rest j H) := (Equiv.funSplitAt j H).symm (x,z)
def slice (v : (J → H) → ℂ) (j : J) (z : Rest j H) := fun x => v (joinAt j x z)

omit [Fintype H] [Fintype J] in
theorem join_here (j : J) (x : H) (z : Rest j H) : joinAt j x z j = x := by
  simp [joinAt,Equiv.funSplitAt_symm_apply]

omit [Fintype H] [Fintype J] in
theorem join_there (j : J) (x : H) (z : Rest j H) {i : J} (hi : i ≠ j) :
    joinAt j x z i = z ⟨i,hi⟩ := by simp [joinAt,Equiv.funSplitAt_symm_apply,hi]

omit [Fintype H] in
theorem entry_insert (j : J) (M : Obs H) (x y : H) (z w : Rest j H) :
    insertAt j M (joinAt j x z) (joinAt j y w) = if z = w then M x y else 0 := by
  rw [insertAt,tens,← mul_prod_erase _ _ (mem_univ j),ite_eq_left rfl,join_here,join_here]
  by_cases e : z = w
  · subst z
    rw [ite_eq_left rfl,prod_eq_one,mul_one]
    intro i hi
    have ne := (mem_erase.mp hi).1
    rw [ite_eq_right ne,eye,join_there _ _ _ ne,join_there _ _ _ ne,ite_eq_left rfl]
  · obtain ⟨i,n⟩ := Function.ne_iff.mp e
    rw [ite_eq_right e,prod_eq_zero (mem_erase.mpr ⟨i.2,mem_univ i.1⟩),mul_zero]
    rw [ite_eq_right i.2,eye,join_there _ _ _ i.2,join_there _ _ _ i.2,ite_eq_right n]

theorem sum_join (j : J) (f : (J → H) → ℂ) :
    ∑ x, f x = ∑ z : Rest j H, ∑ x : H, f (joinAt j x z) := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt j H).symm,Fintype.sum_prod_type,sum_comm]
  rfl

theorem lift_insert (j : J) (M : Obs H) (v : (J → H) → ℂ) (z : Rest j H) (x : H) :
    lift (insertAt j M) v (joinAt j x z) = lift M (slice v j z) x := by
  rw [lift,sum_join j]
  simp [entry_insert,lift,slice]

theorem form_insert (j : J) (M : Obs H) (v : (J → H) → ℂ) :
    form v v (insertAt j M) = ∑ z, form (slice v j z) (slice v j z) M := by
  rw [form,sum_join j]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  rw [sum_join j]
  simp [entry_insert,slice]

theorem slice_iff (o : Ortho V c) (v : (J → H) → ℂ) (j : J) :
    (∀ z, InCode V (slice v j z)) ↔ lift (insertAt j (projection V c)) v = v := by
  constructor
  · intro h
    funext y
    obtain ⟨⟨x,z⟩,rfl⟩ := (Equiv.funSplitAt j H).symm.surjective y
    exact (lift_insert j _ v z x).trans (congrFun ((fixed o _).mp (h z)) x)
  · intro h z
    apply (fixed o _).mpr
    funext x
    rw [← lift_insert,h]
    rfl

omit [Fintype L] in
theorem individual (M : Obs H) (v : (J → H) → ℂ)
    (h : ∀ j, lift (insertAt j M) v = v) :
    lift (power J M) v = v := by
  suffices aux : ∀ S : Finset J, lift (tens fun j => if j ∈ S then M else eye) v = v by
    simpa [power] using aux univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [tens_eye,lift_eye]
  | insert a S ha ih =>
    have e : compose (tens fun j => if j ∈ S then M else eye) (insertAt a M) =
        tens (fun j => if j ∈ insert a S then M else eye) := by
      rw [insertAt,compose_tens]
      congr 1
      funext i
      by_cases hi : i = a
      · simp [hi,ha,left_id]
      · simp [hi,right_id]
    rw [← e,← lift_twice,ih,h]

theorem tensor_slices (o : Ortho V c) (v : (J → H) → ℂ) :
    InCode (power J V) v ↔ ∀ j z, InCode V (slice v j z) := by
  constructor
  · rintro ⟨a,rfl⟩ j
    apply (slice_iff o _ _).mpr
    rw [lift_twice,power,insertAt,compose_tens]
    have e : (fun i => compose V (if i = j then projection V c else eye)) = (fun _ : J => V) := by
      funext i
      split
      · exact proj_code o
      · exact right_id V
    rw [e]
  · intro h
    have e := individual (projection V c) v (fun j => (slice_iff o v j).mp (h j))
    rw [power,projection,← compose_tens (fun _ : J => decode V c) (fun _ => V),← lift_twice] at e
    exact ⟨_,e.symm⟩

assert_kernel_only supported_iff
assert_kernel_only form_insert
assert_kernel_only tensor_slices
end
end TetraStereo.Clar.Quantum
