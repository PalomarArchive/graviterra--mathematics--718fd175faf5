module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityWord

@[expose] public section

/-! # Indexing the alternating hexagons and untouched dimers -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n : ℕ} {E : I → I → Prop}

/-- A simultaneous labeling of both sublattices, by the three slots
of each marked hexagon and by the residual dimer index. -/
structure Layout (I J : Type*) (n : ℕ) where
  R : (Fin n × Tri) ⊕ J ≃ I
  L : (Fin n × Tri) ⊕ J ≃ I

def choose (s : Fin n → Bool) : Equiv.Perm (Fin n × Tri) where
  toFun y := (y.1,step (s y.1) y.2)
  invFun y := (y.1,(step (s y.1)).symm y.2)
  left_inv y := by simp
  right_inv y := by simp

def Layout.drawing (l : Layout I J n) (s : Fin n → Bool) : Equiv.Perm I :=
  l.R.symm.trans ((Equiv.sumCongr (choose s) (Equiv.refl J)).trans l.L)

def Layout.Valid (l : Layout I J n) (E : I → I → Prop) : Prop :=
  ∀ s, Allowed E (l.drawing s)

theorem Layout.face (l : Layout I J n) (s : Fin n → Bool) (k i) :
    l.drawing s (l.R (.inl (k,i))) = l.L (.inl (k,step (s k) i)) := by
  simp [drawing,choose]

theorem Layout.tail (l : Layout I J n) (s : Fin n → Bool) (j : J) :
    l.drawing s (l.R (.inr j)) = l.L (.inr j) := by
  simp [drawing]

private theorem cycle_aux (H : Equiv.Perm I) (x y z : I) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (e : H x = y) (m : H y ≠ y) (t : H z ≠ z)
    (hy : H y ∈ ({x,y,z} : Finset I)) (hz : H z ∈ ({x,y,z} : Finset I)) :
    ∃ p : Tri → I, Function.Injective p ∧ (∀ i, p i ∈ ({x,y,z} : Finset I)) ∧
    (∀ i, p (turn i) = H (p i)) ∧ (∀ v ∈ ({x,y,z} : Finset I), ∃ i, p i = v) := by
  simp only [mem_insert,mem_singleton] at hy hz
  have zx : H z = x :=
    hz.resolve_right fun h => h.elim (fun a => xz (H.injective (e.trans a.symm))) t
  have yy : H y ≠ x := fun g => yz (H.injective (g.trans zx.symm))
  have zy : H y = z := (hy.resolve_left yy).resolve_left m
  refine ⟨![x,y,z],?_,?_,?_,?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp [turn,e,zy,zx]
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem label_cycle (H : Equiv.Perm I) {S : Finset I} (size : S.card = 3)
    (stay : ∀ v ∈ S, H v ∈ S) (move : ∀ v ∈ S, H v ≠ v) :
    ∃ p : Tri → I, Function.Injective p ∧ (∀ i, p i ∈ S) ∧
    (∀ i, p (turn i) = H (p i)) ∧ (∀ v ∈ S, ∃ i, p i = v) := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp size
  have hx := stay x (by simp)
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with e|e|e
  · exact (move x (by simp) e).elim
  · exact cycle_aux H x y z xy xz yz e (move y (by simp)) (move z (by simp))
      (stay y (by simp)) (stay z (by simp))
  have sw : ({x,z,y} : Finset I) = {x,y,z} := by ext; simp [or_comm]
  rw [←sw] at stay move ⊢
  exact cycle_aux H x z y xz xy yz.symm e (move z (by simp)) (move y (by simp))
    (stay z (by simp)) (stay y (by simp))

assert_kernel_only label_cycle

end
end TetraStereo.Clar.Hidden
