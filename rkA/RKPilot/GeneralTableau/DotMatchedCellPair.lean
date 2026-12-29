module
public import RKPilot.GeneralTableau.DotMatchedCellForcing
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

variable {g : CellScale} {D P x : ℝ} {n : ℕ} {T : Table n}

def traceSlopeLaw (J : Data ρ) (T : Table n) (U : Uniform) (w : Wing) (r L K : ℝ)
    (f : Selection) (x y : ℝ) :=
  (traceRate J w r L f x).1⁻¹ *
    (clippedRate J U w r L K f x*y+traceForcing J T U w r L f x)

/-- The physical signed cell law before division by the mesh length. -/
theorem trace_divided_law {a b h : ℝ} (hp : 0 < h) (den : 0 < 1+h*a/2)
    (eq : traceGap f m w L t = alignedFactor h a b*traceGap f m w L s+
      traceResidual J U w r L h f m t s a) :
    let d := dividedGap f m w L h
    (d s-d t)/h = 1/2*(a*d t+b*d s)+dividedForce J U w r L h f m t s := by
  have e : traceResidual J U w r L h f m t s a =
      -(dividedForce J U w r L h f m t s*h^3)/(1+h*a/2) := by
    unfold traceResidual alignedDefect dividedForce flowChord
    dsimp only
    congr 1
    field_simp
    ring
  rw [e,alignedFactor,div_mul_eq_mul_div,← add_div] at eq
  have id := (eq_div_iff den.ne').mp eq
  dsimp only [dividedGap]
  field_simp
  linarith only [id]

set_option maxHeartbeats 1200000 in
theorem CellInterval.cell_pair (c : CellInterval g U r t s x) (j : CellJets g J U w r L K D P)
    (hf : flowOK U (φ J) J r f) (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (hl : L ∈ Icc U.Llo U.Lhi)
    (dt : |dividedGap f m w L g.h t| ≤ g.M) (ds : |dividedGap f m w L g.h s| ≤ g.M)
    (ord : orderTwo T) (row : A06.RowBound T.1 g.M) (wt : ∑ i, |T.2.1 i| ≤ g.M)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) g.h
      (tracePoint m w L t) (tracePoint m w L s))
    {a b : ℝ} (au : |a| ≤ g.M) (bu : |b| ≤ g.M)
    (al : -columnLoss U K*r^2 ≤ a) (bl : -columnLoss U K*r^2 ≤ b)
    (at' : outward w*(traceRate J w r L m t).2-
      traceSlope U f w L t*(traceRate J w r L m t).1 = a*traceGap f m w L t)
    (bs : outward w*(traceRate J w r L m s).2-
      traceSlope U f w L s*(traceRate J w r L m s).1 = b*traceGap f m w L s)
    (den : |g.h*a| ≤ 1)
    (eq : traceGap f m w L t = alignedFactor g.h a b*traceGap f m w L s+
      traceResidual J U w r L g.h f m t s a)
    (err : |traceResidual J U w r L g.h f m t s a| ≤ g.M*g.h^3) :
    let d := dividedGap f m w L g.h
    g.Near 426 (chordSlope d t s)
      (traceSlopeLaw J T U w r L K f x (chordValue d t s x)) := by
  let d := dividedGap f m w L g.h
  let y := chordValue d t s x
  have hp := g.pos
  have ts := sub_pos.mp c.span.1
  have inc : |d s-d t| ≤ g.M^3*g.h := gap_increment au bu err dt ds den eq
  obtain ⟨lt,rt⟩ := chordValue_error (v := d) ts c.middle
  have l := c.column_pair j hf hm hl (left_mem_Icc.mpr ts.le) dt (lt.trans inc) au al at'
  have u := c.column_pair j hf hm hl (right_mem_Icc.mpr ts.le) ds (rt.trans inc) bu bl bs
  obtain ⟨speed,force⟩ := c.forcing j hf hm hl dt ord row wt br
  have av := (g.half.mul (l.add u)).add force
  have dn : 0 < 1+g.h*a/2 := by linarith only [(abs_le.mp den).1]
  have id := trace_divided_law hp dn eq
  let v := clippedRate J U w r L K f x
  rw [← id,show 1/2*(v*y+v*y) = v*y by ring] at av
  have lo := c.valid.2.2.2.1
  have rp := c.rp
  have ap : 0 < U.driftLo*r^2 := by positivity
  have dl := (trace_tangent c.valid hf w hl c.center).2.1
  have inv := speed.inv (ap.trans_le c.span.2) (ap.trans_le dl)
    ((inv_anti₀ ap c.span.2).trans c.inv)
    ((inv_anti₀ ap dl).trans c.inv)
  have result := inv.mul av
  have form : ((s-t)/g.h)⁻¹*((d s-d t)/g.h) = chordSlope d t s := by
    have ps := c.span.1
    unfold chordSlope; field_simp
  rw [form] at result
  exact result

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
