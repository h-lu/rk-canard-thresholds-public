module
public import RKPilot.Finite.FocusDisk

/-! The exact signed polynomial in physical control coordinates. Only the step and the slow variable are rescaled. -/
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

def beta : ℝ := 94041/32451855365842672678315602057625600
def rho : ℝ := 9/4194304

def expansion {K : Type} [Field K] (q d t y z : K) :=
  (14067/117440512*q+5177/470312500*t-9135/134217728*z)*y*z -
  6075/134217728*d*y +
  (32768/11337890625*t-z/1651200)*z^3/y^2 +
  (17214849/4503599627370496*q+2333853/3607101440000000*t-
    1320745581/387309567953862656*z)*y^2*z -
  8620425/9007199254740992*d*y^2 +
  (t/258000000000-339/73873437491200*z)*z^3/y -
  (81/1342177280000000000+1139427/630503947831869440000000000*y+
    1394402769/24178516392292583494123520000000000*y^2)*d*t*z

def principal {K : Type} [Field K] (q d t y z : K) := 4*q*z-3*d-z^2+expansion q d t y z

def setting (q d t : ℂ) : Knobs :=
  let δ := (δ₀:ℂ)*d
  let θ := t/10^9
  ⟨0,(32/7)*((7*t₀/64)*(q-1)-(25/128-9*δ/16)*θ),θ,t₀/43,δ⟩

def realData (q d t h : ℝ) : Data ℝ := ⟨1/4,h,tableau q d t⟩
def spec (q d t h : ℂ) := (setting q d t).scheme.sweep h

theorem original (q d t h : ℝ) :
    (realData q d t h).map Complex.ofRealHom = spec q d t h := by
  simp only [realData,Data.map,tableau,spec,setting,Knobs.scheme,Data.sweep,
    Complex.ofRealHom_eq_coe]
  push_cast
  congr 1
  funext i j
  norm_num [δ₀,t₀]
  left; ring

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
theorem chosen_value (q d t y h : ℂ) (hy : y ≠ 0) :
    total (setting q d t) (rho*y) h chosen =
      beta*y^2*h^2*principal q d t y (80*h*y) := by
  norm_num [total,chosen,term,Book.coeff,Book.positive,Book.mag,Book.degH,
    setting,t₀,δ₀,beta,rho,principal,expansion]
  field_simp
  ring

end Focus

end Inner

end
end RKPilot.Physical.Finite
