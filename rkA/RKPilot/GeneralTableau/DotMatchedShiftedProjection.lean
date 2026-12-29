module
public import RKPilot.GeneralTableau.DotMatchedShiftedArc
import all RKPilot.GeneralTableau.BridgeDetuningSelection
import all RKPilot.GeneralTableau.OverlapOrbit

/-! The physical projection estimate on the positive sources reached by
the shifted collar. Use the same physical chart for both the actual step
and the finite difference at distance r. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open AdmissionJets BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}


theorem reached_projection {A E K M W : ℝ} (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M)
    (d1 : U.δ ≤ 1) (smallR : r ≤ U.δ/8)
    (cap : M*(1+W)+1 ≤ A) (wp : |L| ≤ W) (Mp : 0 ≤ M) (kp : 0 ≤ K) (ep : 1 ≤ E)
    (rp : 0 < r) (hp : 0 < h) (hs : h ≤ 1/6) (small : 18*E*h ≤ 1/4)
    (kr : K*r ≤ 1) (hL : L ∈ Icc U.Llo U.Lhi) :
    let C := projectionConstant E (M*(1+W)) K
    CenterChange J φ U w L C ∧ ReachedCells T J φ U w d r h L K C := by
  let C := projectionConstant E (M*(1+W)) K
  have mL := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) wp) Mp
  have cc : projectionConstant E (M*(1+|L|)) K ≤ C := by dsimp [C,projectionConstant]; gcongr
  have sx {z : ℝ} (hz : 0 < z) : |(base w L z).1| = z := by
    cases w <;> simp [base,outward,abs_of_pos hz]
  have nz {z : ℝ} (hz : 0 < z) : (base w L z).1 ≠ 0 := by
    intro eq; have b := sx hz; rw [eq,abs_zero] at b; linarith
  constructor
  · intro u hu t ht
    have diff := ref.change (base w L u).1 (base w L t).1 L
      ((sx hu.1).trans_le hu.2) ((sx ht.1).trans_le ht.2) (nz hu.1) (nz ht.1)
    have coef : M*(1+W) ≤ C := by
      have nn := mul_nonneg Mp (show 0 ≤ 1+W by linarith only [wp,abs_nonneg L])
      dsimp [C,projectionConstant]; nlinarith only [ep,kp,nn,mul_nonneg (sub_nonneg.mpr ep) (add_nonneg kp nn)]
    exact (by simpa [base,← mul_sub,abs_mul,OverlapOrbit.sign_abs] using diff :
      _ ≤ M*(1+|L|)*|t-u|).trans (mul_le_mul_of_nonneg_right (mL.trans coef) (abs_nonneg _))
  intro q loc val
  have room : q.1+r ≤ U.δ := by linarith only [loc.2,smallR]
  have dom : q.1 ≤ U.δ := by linarith only [room,rp]
  have b : |collarGamma J φ (base w L q.1)| ≤ M*(1+|L|) :=
    ref.height _ _ ((sx loc.1).trans_le dom) (nz loc.1)
  have vb : |q.2| ≤ A := by
    linarith only [abs_sub_abs_le_abs_sub q.2 (collarGamma J φ (base w L q.1)),val,kr,cap,mL,b]
  have jet := physical_jet raw ref Mp kp ep rp hp hs small hL loc.1 (dom.trans d1) room vb val (val.trans kr)
  refine ⟨jet.regular,fun a => (jet.projection a).trans ?_,jet.forcing.trans ?_,jet.normal.trans ?_⟩
  · gcongr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc hp.le) (add_nonneg loc.1.le rp.le)
  · gcongr

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
