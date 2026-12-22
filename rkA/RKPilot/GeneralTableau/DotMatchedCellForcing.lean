module
public import RKPilot.GeneralTableau.DotMatchedNormalPair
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

def traceForcing (J : Data ρ) (T : Table n) (U : Uniform) (w : Wing) (r L : ℝ)
    (f : Selection) (x : ℝ) :=
  let Y := tracePoint f w L x
  let V := physicalField J w r L Y
  let A := (traceRate J w r L f x).1
  let p := traceSlope U f w L x
  let Q := physicalTrap J T w r L Y
  let dA := outward w*(physicalJac J w r L Y V).1
  let dP := traceJet U f w L 2 x*A
  let chord := (-1/12)*(traceJet U f w L 3 x*(A*A*A))
  Q.2-1/2*(p+p)*(outward w*Q.1)+1/4*dA*dP-chord

def dividedForce (J : Data ρ) (U : Uniform) (w : Wing) (r L h : ℝ)
    (f m : Selection) (t s : ℝ) :=
  let V := traceRate J w r L m
  let p := traceSlope U f w L
  let Ex := s-t-h/2*((V t).1+(V s).1)
  let Ey := traceY m w L s-traceY m w L t-h/2*(outward w*(V t).2+outward w*(V s).2)
  Ey/h^3-1/2*(p t+p s)*(Ex/h^3)+1/4*(((V s).1-(V t).1)/h)*((p s-p t)/h)-
    flowChord f U w L t s/h^3

set_option maxHeartbeats 1000000 in
theorem CellInterval.forcing (c : CellInterval g U r t s x) (j : CellJets g J U w r L K D P)
    (hf : flowOK U (φ J) J r f) (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (hl : L ∈ Icc U.Llo U.Lhi)
    (dt : |dividedGap f m w L g.h t| ≤ g.M)
    (ord : orderTwo T) (row : A06.RowBound T.1 g.M) (wt : ∑ i, |T.2.1 i| ≤ g.M)
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) g.h
      (tracePoint m w L t) (tracePoint m w L s)) :
    g.Near 9 ((s-t)/g.h) (traceRate J w r L f x).1 ∧
    g.Near 333 (dividedForce J U w r L g.h f m t s) (traceForcing J T U w r L f x) := by
  let V := physicalField J w r L
  let A := (traceRate J w r L f x).1
  let R := traceRate J w r L m
  let X := tracePoint m w L t
  let Y := tracePoint f w L x
  let Q := tracePoint m w L s
  let σ := outward w
  let h := g.h
  let e := (h^3)⁻¹ • (Q-X-(h/2) • (V X+V Q))
  let Ex := s-t-h/2*((R t).1+(R s).1)
  let Ey := traceY m w L s-traceY m w L t-h/2*(σ*(R t).2+σ*(R s).2)
  have ts := c.middle.1.trans c.middle.2
  have ht := left_mem_Icc.mpr ts
  have hs := right_mem_Icc.mpr ts
  have xs := trace_in_stage c.valid hm w hl (Ico_subset_Icc_self c.left)
  have qs := trace_in_stage c.valid hm w hl (Ico_subset_Icc_self c.right)
  have ys := trace_in_stage c.valid hf.1 w hl (Ico_subset_Icc_self c.center)
  obtain ⟨move,dv,tr⟩ := j.trap_pair xs ys (c.position hf.1 w hl ht dt).1 qs ord row wt br
  have sg := outward_unit g w
  have sqσ : σ*σ = 1 := by cases w <;> norm_num [σ,outward]
  have ma : σ*(dividedStageMove h X Q).1 = (s-t)/h := by
    change σ*(h⁻¹*(σ*s-σ*t)) = _
    rw [div_eq_inv_mul]
    linear_combination h⁻¹*(s-t)*sqσ
  have mb : σ*(V Y).1 = A := by
    change σ*(σ*A)=A
    rw [← mul_assoc,sqσ,one_mul]
  have m' := sg.mul move.fst
  rw [ma,mb] at m'
  have da : σ*(dividedStageRate V h X Q).1 = ((R s).1-(R t).1)/h := by
    change σ*(h⁻¹*(σ*(R s).1-σ*(R t).1))=_
    rw [div_eq_inv_mul]
    linear_combination h⁻¹*((R s).1-(R t).1)*sqσ
  have ax := sg.mul dv.fst
  rw [da] at ax
  have ex : σ*e.1=Ex/h^3 := by
    change σ*((h^3)⁻¹*(σ*s-σ*t-h/2*(σ*(R t).1+σ*(R s).1)))=_
    rw [div_eq_inv_mul]
    dsimp only [Ex]
    linear_combination (h^3)⁻¹*(s-t-h/2*((R t).1+(R s).1))*sqσ
  have ey : e.2 = Ey/h^3 := by rw [div_eq_inv_mul]; rfl
  have x' := sg.mul tr.fst
  have y' := tr.snd
  rw [ex] at x'
  rw [ey] at y'
  obtain ⟨dp,chord⟩ := c.flow_pair hf.1 w hl m'
  have slope := g.half.mul ((c.slope_near hf.1 w hl ht).add (c.slope_near hf.1 w hl hs))
  have cross := ((g.unitBound (by norm_num : |(1/4:ℝ)| ≤ 1)).mul ax).mul dp
  exact ⟨m',((y'.sub (slope.mul x')).add cross).sub chord⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
