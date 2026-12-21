module

public import TetraStereo.Combinatorics.UniversalMolClarSupportWords

@[expose] public section

/-! # Peeling a site of degree one or two

The collective flip equation at the two locally constant strings
is exactly what is needed to reconstruct the ambiguous coefficient.
Every other coefficient reads off one dimer summand directly.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {S : Finset V} {i a b : V}
  {f g : Spin V → ℂ} {x : Spin V}

def part (i a : V) (u : Spin V → Bool) (f : Spin V → ℂ) : Spin V → ℂ :=
  fun x => parity (u x) * f (assign i a x (u x))

theorem Uses.part {u : Spin V → Bool} (h : Uses S f)
    (k : ∀ x y : Spin V, (∀ j ∈ cut S i a, x j = y j) → u x = u y) :
    Uses (cut S i a) (part i a u f) := by
  intro x y e
  unfold Support.part
  rw [k x y e]
  congr 1
  refine h _ _ fun j hj => ?_
  by_cases ji : j = i
  · simp [ji]
  by_cases ja : j = a
  · subst j
    rw [assign_second (Ne.symm ji),assign_second (Ne.symm ji)]
  · rw [assign_away ji ja,assign_away ji ja,e j (mem_cut.mpr ⟨ja,ji,hj⟩)]

omit [DecidableEq V] in
theorem attach_same (e : x i = x a) : attach i a f x = 0 := by
  simp [attach,e]

theorem part_same {u : Spin V → Bool} (e : x i ≠ x a) (h : u x = x i) :
    attach i a (part i a u f) x = f x := by
  rw [attach,bracket,ite_eq_right e,part,h,assign_eq e,← mul_assoc,parity_sq,one_mul]

theorem part_other {u : Spin V → Bool} (e : x i ≠ x a) (h : u x = x a) :
    attach i a (part i a u f) x = -f (assign i a x (x a)) := by
  have eq : parity (x i) * parity (x a) = -1 := by
    cases z : x i <;> cases w : x a <;> simp_all [parity]
  rw [attach,bracket,ite_eq_right e,part,h,← mul_assoc,eq,neg_one_mul]

theorem flipped_assign (d : i ≠ a) (e : x i ≠ x a) :
    flipAt a (flipAt i x) = assign i a x (x a) := by
  funext j
  by_cases ji : j = i
  · have t : (!(x i)) = x a := by cases z : x i <;> cases w : x a <;> simp_all
    subst j
    rw [flip_away d,flip_here,assign_first,t]
  by_cases ja : j = a
  · subst j
    rw [flip_here,flip_away d.symm,assign_second d]
  · rw [flip_away ja,flip_away ji,assign_away ji ja]

theorem at_equal (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a)
    (h : collective S f = 0) (e : x i ≠ x a) :
    f x + (f (assign i a x (x a)) + ∑ j ∈ cut S i a, f (flipAt j (flipAt i x))) = 0 := by
  have g := congrFun h (flipAt i x)
  rw [collective,split_sum hi ha d,flip_twice,flipped_assign d e,Pi.zero_apply] at g
  exact g

theorem flipped_equal (d : i ≠ a) (e : x i ≠ x a) {j : V} (ji : j ≠ i) (ja : j ≠ a) :
    (flipAt j (flipAt i x)) i = (flipAt j (flipAt i x)) a := by
  rw [flip_away ji.symm,flip_away ja.symm,flip_here,flip_away d.symm]
  cases z : x i <;> cases w : x a <;> simp_all

theorem split_one (hi : i ∈ S) (ha : a ∈ S) (d : i ≠ a)
    (h : collective S f = 0) (hz : ∀ x, x i = x a → f x = 0) :
    f = attach i a (part i a (fun _ => false) f) := by
  funext x
  by_cases e : x i = x a
  · rw [hz x e,attach_same e]
  by_cases l : false = x i
  · exact (part_same e l).symm
  have k : false = x a := by cases z : x i <;> cases w : x a <;> simp_all
  have g := at_equal hi ha d h e
  have vanish : (∑ j ∈ cut S i a, f (flipAt j (flipAt i x))) = 0 := by
    refine sum_eq_zero fun j hj => hz _ ?_
    exact flipped_equal d e (mem_cut.mp hj).2.1 (mem_cut.mp hj).1
  rw [vanish,add_zero] at g
  rw [part_other e k]
  exact eq_neg_of_add_eq_zero_left g

theorem split_two (hi : i ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (d : i ≠ a) (e : i ≠ b) (r : a ≠ b)
    (h : collective S f = 0) (hz : ∀ x, x i = x a → x i = x b → f x = 0) :
    f = attach i a (part i a (fun x => x b) f) +
      attach i b (part i b (fun x => x a) f) := by
  funext x
  rw [Pi.add_apply]
  by_cases s : x i = x a
  · rw [attach_same s,zero_add]
    by_cases t : x i = x b
    · rw [hz x s t,attach_same t]
    exact (part_same t s.symm).symm
  by_cases t : x i = x b
  · rw [attach_same t,add_zero]
    exact (part_same s t.symm).symm
  have eq : x a = x b := by cases z : x i <;> cases w : x a <;> cases u : x b <;> simp_all
  have g := at_equal hi ha d h s
  have m : b ∈ cut S i a := mem_cut.mpr ⟨r.symm,e.symm,hb⟩
  have vanish : (∑ j ∈ (cut S i a).erase b, f (flipAt j (flipAt i x))) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨jb,hj⟩ := mem_erase.mp hj
    obtain ⟨ja,ji,_⟩ := mem_cut.mp hj
    exact hz _ (flipped_equal d s ji ja) (flipped_equal e t ji jb)
  rw [← add_sum_erase _ _ m,vanish,add_zero,flipped_assign e t] at g
  rw [part_other s eq.symm,part_other t eq]
  linear_combination g

assert_kernel_only split_one
assert_kernel_only split_two
end
end TetraStereo.Clar.Support
