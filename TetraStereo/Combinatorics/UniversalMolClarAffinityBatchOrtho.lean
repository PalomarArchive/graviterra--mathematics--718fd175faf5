module

public import TetraStereo.Combinatorics.UniversalMolClarAffinityBatchFirst

@[expose] public section

/-! # Orthonormal coordinates adapted to the first outcomes -/
namespace TetraStereo.Clar.Affinity.Batch
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def normal (x y : Dir) : Dir :=
  ⟨x.y*y.z-x.z*y.y,x.z*y.x-x.x*y.z,x.x*y.y-x.y*y.x⟩

def coords (x y z a : Dir) : Dir := ⟨inner x a,inner y a,inner z a⟩

theorem symm (a b : Dir) : inner a b = inner b a := by
  unfold inner; ring

theorem frame_identity {x y : Dir}
    (xx : inner x x = 1) (yy : inner y y = 1) (xy : inner x y = 0) (a b : Dir) :
    inner x a*inner x b + inner y a*inner y b +
      inner (normal x y) a*inner (normal x y) b = inner a b := by
  have h : inner y y * inner x a*inner x b + inner x x * inner y a*inner y b +
      inner (normal x y) a*inner (normal x y) b -
      inner x y * (inner x a * inner y b + inner y a * inner x b) =
      (inner x x * inner y y - inner x y ^ 2) * inner a b := by
    simp only [normal,inner]
    ring
  simpa [xx,yy,xy] using h

structure Ortho (x y z : Dir) : Prop where
  xx : inner x x = 1
  yy : inner y y = 1
  zz : inner z z = 1
  xy : inner x y = 0
  xz : inner x z = 0
  yz : inner y z = 0

theorem complete_axes {x y : Dir}
    (xx : inner x x = 1) (yy : inner y y = 1) (xy : inner x y = 0) :
    Ortho x y (normal x y) := by
  refine ⟨xx,yy,?_,xy,?_,?_⟩
  · have h : inner (normal x y) (normal x y) =
        inner x x * inner y y - (inner x y)^2 := by
      simp only [normal,inner]; ring
    rw [h,xx,yy,xy]
    norm_num
  all_goals simp only [normal,inner]; ring

theorem Ortho.dot {x y z : Dir} (h : Ortho x y z) (a b : Dir) :
    inner (coords x y z a) (coords x y z b) = inner a b := by
  have e := frame_identity h.xx h.yy h.xy
  have d (w : Dir) : inner (normal x y) z * inner (normal x y) w = inner z w := by
    simpa only [h.xz,h.yz,zero_mul,zero_add] using e z w
  change inner x a*inner x b + inner y a*inner y b + inner z a*inner z b = _
  rw [← d a,← d b,mul_mul_mul_comm (inner (normal x y) z),d,h.zz,one_mul]
  exact e _ _

assert_kernel_only Ortho.dot

end
end TetraStereo.Clar.Affinity.Batch
