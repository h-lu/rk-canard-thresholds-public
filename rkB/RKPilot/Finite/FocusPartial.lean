module
public import RKPilot.Finite.FocusHol

/-! Explicit first and second partials of the signed approximation. The slow column is scaled by y. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

def tiny (y : ℝ) := 81/1342177280000000000+1139427/630503947831869440000000000*y+
    1394402769/24178516392292583494123520000000000*y^2

def dz (q d t y z : ℝ) :=
  (14067/117440512*q+5177/470312500*t-2*9135/134217728*z)*y +
  (3*32768/11337890625*t-4*z/1651200)*z^2/y^2 +
  (17214849/4503599627370496*q+2333853/3607101440000000*t-
    2*1320745581/387309567953862656*z)*y^2 +
  (3*t/258000000000-4*339/73873437491200*z)*z^2/y - tiny y*d*t

def dzz (t y z : ℝ) :=
  -2*9135/134217728*y + (6*32768/11337890625*t-12*z/1651200)*z/y^2 -
    2*1320745581/387309567953862656*y^2 +
  (6*t/258000000000-12*339/73873437491200*z)*z/y

def dzq (y : ℝ) := 14067/117440512*y+17214849/4503599627370496*y^2
def dq (y z : ℝ) := dzq y*z
def dzd (t y : ℝ) := -tiny y*t
def dd (t y z : ℝ) := -6075/134217728*y-8620425/9007199254740992*y^2+dzd t y*z

def tail_y (q d t y z : ℝ) :=
  2*(17214849/4503599627370496*q+2333853/3607101440000000*t-
    1320745581/387309567953862656*z)*y^2*z -
  2*8620425/9007199254740992*d*y^2 -
  (t/258000000000-339/73873437491200*z)*z^3/y -
  (1139427/630503947831869440000000000*y+
    2*1394402769/24178516392292583494123520000000000*y^2)*d*t*z

def log_y (q d t y z : ℝ) :=
  (14067/117440512*q+5177/470312500*t-9135/134217728*z)*y*z -
  6075/134217728*d*y -
  2*(32768/11337890625*t-z/1651200)*z^3/y^2 + tail_y q d t y z

variable {q d t y z : ℝ}

local macro "derive_real" : tactic => `(tactic|
  (apply HasDerivAt.congr_deriv
   · repeat' first
       | exact hasDerivAt_const _ _
       | exact hasDerivAt_id' _
       | apply HasDerivAt.fun_pow
       | apply HasDerivAt.fun_sub
       | apply HasDerivAt.fun_add
       | apply HasDerivAt.div_const
       | apply HasDerivAt.fun_div
       | apply HasDerivAt.fun_mul
     all_goals try positivity))

theorem step_partial (q d t y z : ℝ) :
    HasDerivAt (fun u => principal q d t y u) (4*q-2*z+dz q d t y z) z := by
  unfold principal expansion
  derive_real
  unfold dz tiny
  ring

theorem gain_partial (q d t y z : ℝ) :
    HasDerivAt (fun u => principal u d t y z) (4*z+dq y z) q := by
  unfold principal expansion
  derive_real
  unfold dq dzq
  ring

theorem chain_partial (q d t y z : ℝ) :
    HasDerivAt (fun u => principal q u t y z) (-3+dd t y z) d := by
  unfold principal expansion
  derive_real
  unfold dd dzd tiny
  ring

theorem slow_partial (q d t z : ℝ) (hy : 0 < y) :
    HasDerivAt (fun u => principal q d t u z) (log_y q d t y z/y) y := by
  unfold principal expansion
  derive_real
  unfold log_y tail_y
  field_simp
  ring

theorem step_step (q d t y z : ℝ) :
    HasDerivAt (fun u => 4*q-2*u+dz q d t y u) (-2+dzz t y z) z := by
  unfold dz
  derive_real
  unfold dzz
  ring

theorem step_gain (q d t y z : ℝ) :
    HasDerivAt (fun u => 4*u-2*z+dz u d t y z) (4+dzq y) q := by
  unfold dz
  derive_real
  unfold dzq
  ring

theorem step_chain (q d t y z : ℝ) :
    HasDerivAt (fun u => 4*q-2*z+dz q u t y z) (dzd t y) d := by
  unfold dz
  derive_real
  unfold dzd
  ring

end Focus

end Inner

end
end RKPilot.Physical.Finite
