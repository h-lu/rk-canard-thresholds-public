module
public import RKPilot.Finite.FocusScale
public import RKPilot.Finite.CauchyReal
public import RKPilot.Finite.ScanBands

/-! The trial in the paper's coordinates. Attack parameters are kept in the scaled physical coordinate cp times L. -/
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

variable {q d t y z k : ℝ}
def B (q d t y h : ℝ) := (realData q d t h).column (rho*y)
def P0 (q d t y h : ℝ) := cp*B q d t y h/(rho*y)
def trial (q d t y z : ℝ) := (B q d t y (z/(80*y))-B q d t y 0)/(beta*z^2/6400)
def offer (q d t y k : ℝ) := P0 q d t y (u*k)
def surface (w : Wing) (q d t y k D : ℝ) :=
  81/200*(realData q d t (u*k)).height (-(5/3)*w.sign*D) (rho*y)

theorem rho_eq (y : ℝ) : rho*y = (9/8)*eta y := by unfold rho eta; ring

theorem scale_eq (y k : ℝ) :
    beta*(zStep y k)^2/6400 = rho*y*normalizedFactor y k := by
  unfold beta rho normalizedFactor zStep e u
  ring

theorem trial_eq (q d t : ℝ) (hy : 0 < y) (k : ℝ) :
    trial q d t y (zStep y k) =
      (offer q d t y k-offer q d t y 0)/(cp*normalizedFactor y k) := by
  have a : 0 < cp := by norm_num [cp,u]
  have b : 0 < rho := by norm_num [rho]
  rw [trial,show zStep y k/(80*y) = u*k by unfold zStep e u; field_simp; ring,scale_eq,
    offer,offer,mul_zero,P0,P0,← sub_div,← mul_sub]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem B_complex (q d t y h : ℝ) :
    (B q d t y h:ℂ) = rate q d t y h := by
  change Complex.ofRealHom ((realData q d t h).column (rho*y)) = _
  rw [Data.map_column,original,map_mul,Complex.ofRealHom_eq_coe,Complex.ofRealHom_eq_coe]; rfl

theorem P_complex (q d t y h : ℝ) :
    (P0 q d t y h:ℂ) = candidate q d t y h := by
  unfold P0 candidate
  push_cast
  rw [B_complex]

theorem trial_complex (q d t y z : ℝ) :
    (trial q d t y z:ℂ) = scaled q d t y z := by
  rw [trial, scaled]
  refine (Complex.ofReal_div _ _).trans (congrArg₂ (· / ·) ?_ ?_)
  · refine (Complex.ofReal_sub _ _).trans (congrArg₂ (· - ·) ?_ ?_)
    · refine (B_complex _ _ _ _ _).trans (congrArg (rate _ _ _ _) ?_)
      push_cast
      rfl
    · exact (B_complex _ _ _ _ _).trans (congrArg (rate _ _ _ _) Complex.ofReal_zero)
  · push_cast
    rfl

theorem principal_complex (q d t y z : ℝ) :
    ((principal q d t y z:ℝ):ℂ) = principal (q:ℂ) d t y z := by
  unfold principal expansion
  push_cast
  rfl

theorem panel (a : Scan.Slice q d t y) : Panel q d t y := by
  have i := a.gain_mem
  have j := a.chain_mem
  have l := a.moment_mem
  have h := a.arg
  norm_num [qRange,dRange,yRange,yMin,yMax,tRange] at i j l h
  constructor
  · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  all_goals rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith

theorem price (a : Scan.Slice q d t y) (hk : k ∈ Icc 0 (5/2)) :
    |offer q d t y k-pCenter| ≤ 1/10^5 := by
  have u' : ‖((u*k:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    unfold u; constructor <;> linarith only [hk.1,hk.2]
  have e := (panel a).attack u'
  rwa [← P_complex,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e

theorem trial_error (a : Scan.Slice q d t y) (hk : k ∈ stepRange) :
    |trial q d t y (zStep y k)-principal q d t y (zStep y k)| ≤ 2/10^5 := by
  have u' : ‖((u*k:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    unfold u; constructor <;> linarith only [hk.1,hk.2]
  have m : ((u*k:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num [u] : 0 < u) hk.1).ne'
  have e := (panel a).full m u'
  have s : 80*((u*k:ℝ):ℂ)*y = ((zStep y k:ℝ):ℂ) := by
    unfold u zStep Physical.e
    push_cast; ring
  rwa [s,← trial_complex,← principal_complex,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e

end Focus

end Inner

end
end RKPilot.Physical.Finite
