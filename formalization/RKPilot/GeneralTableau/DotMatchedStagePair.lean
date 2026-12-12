module
public import RKPilot.GeneralTableau.DotMatchedPhysicalHessian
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

/-- Stage comparisons use the physical field, including its slow r² factor.
The second endpoint is a prescribed flow point in the same cell. -/
structure CellJets (g : CellScale) (J : Data ρ) (U : Uniform) (w : Wing)
    (r L K D P : ℝ) : Prop where
  jet : PhysicalJets J U w r L K D P
  k : K ≤ g.M
  d : D ≤ g.M
  p : P ≤ g.M

theorem CellJets.compare {i : ℕ} (c : CellJets g J U w r L K D P)
    (xs : X ∈ U.stageRegion) (ys : Y ∈ U.stageRegion) (dx : ‖X-Y‖ ≤ g.M^i*g.h) :
    g.Near (i+1) (physicalField J w r L X) (physicalField J w r L Y) ∧
    g.Near (i+1) (physicalJac J w r L X) (physicalJac J w r L Y) ∧
    g.Near (i+1) (physicalQuadratic J w r L X) (physicalQuadratic J w r L Y) := by
  have m : g.M ≤ g.M^(i+1) := by simpa using g.inc (show 1 ≤ i+1 by omega)
  have e : g.M*‖X-Y‖ ≤ g.M^(i+1)*g.h := (mul_le_mul_of_nonneg_left dx g.mp.le).trans_eq
    (by rw [pow_succ',mul_assoc])
  exact ⟨⟨(c.jet.value X xs).trans (c.k.trans m),(c.jet.value Y ys).trans (c.k.trans m),
      (c.jet.lip X xs Y ys).trans ((mul_le_mul_of_nonneg_right c.k (norm_nonneg _)).trans e)⟩,
    ⟨(c.jet.jac X xs).trans (c.k.trans m),(c.jet.jac Y ys).trans (c.k.trans m),
      (c.jet.jaclip X xs Y ys).trans ((mul_le_mul_of_nonneg_right c.d (norm_nonneg _)).trans e)⟩,
    ⟨(c.jet.quad X xs).trans (c.d.trans m),(c.jet.quad Y ys).trans (c.d.trans m),
      (c.jet.quadlip X xs Y ys).trans ((mul_le_mul_of_nonneg_right c.p (norm_nonneg _)).trans e)⟩⟩

def cellMean {n : ℕ} (a : Fin n → ℝ) (v : Fin n → Plane) :=
  ∑ i, a i • v i

theorem cell_mean_near {i : ℕ} {a : Fin n → ℝ} {v u : Fin n → Plane}
    (wt : ∑ j, |a j| ≤ g.M) (e : ∀ j, g.Near i (v j) (u j)) :
    g.Near (i+1) (cellMean a v) (cellMean a u) := by
  have m := (g.p i).le
  have b (V : Fin n → Plane) (bnd : ∀ j, ‖V j‖ ≤ g.M^i) : ‖cellMean a V‖ ≤ g.M^(i+1) :=
    (weighted_sum _ _ wt m bnd).trans_eq (by rw [pow_succ'])
  refine ⟨b v (fun j => (e j).left),b u (fun j => (e j).right),?_⟩
  rw [show cellMean a v-cellMean a u = cellMean a (fun j => v j-u j) by
    simp only [cellMean,smul_sub,Finset.sum_sub_distrib]]
  exact (weighted_sum _ _ wt (mul_nonneg m g.pos.le) (fun j => (e j).err)).trans_eq
    (by rw [pow_succ',mul_assoc])

theorem CellJets.stage_move {a : Fin n → ℝ} (c : CellJets g J U w r L K D P)
    (_xs : X ∈ U.stageRegion) (ys : Y ∈ U.stageRegion) (dx : ‖X-Y‖ ≤ g.M^5*g.h)
    (zs : ∀ i, Z i ∈ U.stageRegion)
    (wt : ∑ i, |a i| ≤ g.M)
    (mv : ∀ i, ‖Z i-X‖ ≤ g.M^2*g.h)
    (eq : Q = X+g.h • cellMean a (fun j => physicalField J w r L (Z j))) :
    g.Near 8 (dividedStageMove g.h X Q) ((∑ j, a j) • physicalField J w r L Y) := by
  let V := physicalField J w r L
  have near (i) : g.Near 7 (V (Z i)) (V Y) := by
    have x : ‖Z i-Y‖ ≤ g.M^6*g.h := by
      have bnd := (mv i).trans (mul_le_mul_of_nonneg_right (g.inc (show 2 ≤ 5 by decide)) g.pos.le)
      exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans ((add_le_add bnd dx).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.twice 5) g.pos.le))
    exact (c.compare (zs i) ys x).1
  have e := cell_mean_near (u := fun _ => V Y) wt near
  unfold dividedStageMove
  rw [eq,add_sub_cancel_left,inv_smul_smul₀ g.pos.ne',Finset.sum_smul]
  exact e

theorem CellJets.divided_rates (c : CellJets g J U w r L K D P)
    (xs : X ∈ U.stageRegion) (ys : Y ∈ U.stageRegion) (dx : ‖X-Y‖ ≤ g.M^5*g.h)
    (qs : Q ∈ U.stageRegion) (move : ‖Q-X‖ ≤ g.M^2*g.h) {v : Plane}
    (close : g.Near 8 (dividedStageMove g.h X Q) v) :
    let V := physicalField J w r L
    let A := physicalJac J w r L
    let C := physicalQuadratic J w r L
    let d := dividedStageMove g.h X Q
    g.Near 21 (dividedStageRate V g.h X Q) (A Y v) ∧
    g.Near 32 (C X d d+dividedStageTaylor V g.h X Q (A X) (C X)) (C Y v v) := by
  let V := physicalField J w r L
  let A := physicalJac J w r L
  let C := physicalQuadratic J w r L
  let d := dividedStageMove g.h X Q
  obtain ⟨_,a,b⟩ := c.compare xs ys dx
  have hp := g.pos
  have mp := g.mp
  have rem : ‖dividedStageRate V g.h X Q-A X d‖ ≤ g.M^5*g.h := by
    dsimp only [d,dividedStageRate,dividedStageMove]
    rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left ((c.jet.rem _ xs _ qs).trans
      (mul_le_mul c.d (pow_le_pow_left₀ (norm_nonneg _) move 2) (sq_nonneg _) mp.le))
      (inv_pos.mpr hp).le).trans_eq ?_
    field_simp
  have err : ‖dividedStageTaylor V g.h X Q (A X) (C X)‖ ≤ g.M^7*g.h := by
    rw [dividedStageTaylor,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (g.h^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((c.jet.cubic _ xs _ qs).trans
      (mul_le_mul c.p (pow_le_pow_left₀ (norm_nonneg _) move 3) (by positivity) mp.le))
      (by positivity)).trans_eq ?_
    field_simp
  refine ⟨(a.run close).replace rem,((b.run close).run close).replace ?_⟩
  rw [add_sub_cancel_left]
  exact err

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
