module
public import RKPilot.GeneralTableau.DotMatchedStagePair
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {g : CellScale} {D P : ℝ} {n : ℕ} {T : Table n}
  {X Q Y : Plane} {Z : Fin n → Plane}

/-- The same ideal value for any cell containing a given flow point.
It uses the original tableau of this outward step. -/
def physicalTrap (J : Data ρ) (T : Table n) (w : Wing) (r L : ℝ) (Y : Plane) : Plane :=
  let V := physicalField J w r L Y
  let A := physicalJac J w r L Y
  let C := physicalQuadratic J w r L Y
  let d := fun i => T.2.2 i • V
  A (planeContrast T (fun i => A (d i)))+
    planeTrap T (fun i => C (d i) (d i)) (C V V)

theorem CellScale.half (g : CellScale) : g.Near 0 (1/2:ℝ) (1/2) :=
  g.unitBound (by norm_num)

theorem stage_contrast_near {u v : Fin n → Plane}
    (row : A06.RowBound T.1 g.M) (wt : ∑ j, |T.2.1 j| ≤ g.M)
    (near : ∀ i, g.Near 21 (u i) (v i)) :
    g.Near 47 (planeContrast T u) (planeContrast T v) := by
  have rows (i) : g.Near 22 (planeRow T u i) (planeRow T v i) := cell_mean_near (row i) near
  exact (cell_mean_near wt rows).sub (g.half.smul (cell_mean_near wt near))

theorem stage_trap_near {u v : Fin n → Plane} {x y : Plane}
    (wt : ∑ j, |T.2.1 j| ≤ g.M) (near : ∀ i, g.Near 32 (u i) (v i))
    (out : g.Near 32 x y) :
    g.Near 67 (planeTrap T u x) (planeTrap T v y) :=
  (cell_mean_near wt near).sub (g.half.smul out)

set_option maxHeartbeats 800000 in
theorem CellJets.trap_pair (c : CellJets g J U w r L K D P)
    (xs : X ∈ U.stageRegion) (ys : Y ∈ U.stageRegion) (dx : ‖X-Y‖ ≤ g.M^5*g.h)
    (qs : Q ∈ U.stageRegion) (ord : orderTwo T)
    (row : A06.RowBound T.1 g.M) (wt : ∑ j, |T.2.1 j| ≤ g.M)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) g.h X Q) :
    let V := physicalField J w r L
    g.Near 8 (dividedStageMove g.h X Q) (V Y) ∧
    g.Near 21 (dividedStageRate V g.h X Q) (physicalJac J w r L Y (V Y)) ∧
    g.Near 122 ((g.h^3)⁻¹ • (Q-X-(g.h/2) • (V X+V Q))) (physicalTrap J T w r L Y) := by
  obtain ⟨Z,zs,eq,out⟩ := physical_stage_read g.pos br
  let V := physicalField J w r L
  let A := physicalJac J w r L
  let C := physicalQuadratic J w r L
  have travel {q : Plane} (a : Fin n → ℝ) (bnd : ∑ i, |a i| ≤ g.M)
      (e : q = X+g.h • cellMean a (fun j => V (Z j))) : ‖q-X‖ ≤ g.M^2*g.h := by
    rw [e,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos g.pos,mul_comm _ g.h,sq]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ bnd g.mp.le
      (fun j => (c.jet.value _ (zs j)).trans c.k)) g.pos.le
  have mv (i) : ‖Z i-X‖ ≤ g.M^2*g.h := travel _ (row i) (eq i)
  have mq : ‖Q-X‖ ≤ g.M^2*g.h := travel _ wt out
  have d (i) := c.stage_move xs ys dx zs (row i) mv (eq i)
  have ds := c.stage_move xs ys dx zs wt mv out
  rw [ord.2.1,one_smul] at ds
  have samples (i) := c.divided_rates xs ys dx (zs i) (mv i) (d i)
  have endpoint := c.divided_rates xs ys dx qs mq ds
  have a := (c.compare xs ys dx).2.1
  refine ⟨ds,endpoint.1,?_⟩
  rw [divided_trap_identity ord g.pos eq out (A X) (C X)]
  have near := (a.run (stage_contrast_near row wt (fun i => (samples i).1))).add
    (stage_trap_near wt (fun i => (samples i).2) endpoint.2)
  simp_rw [ord.1] at near
  exact near

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
