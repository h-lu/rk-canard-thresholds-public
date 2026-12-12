module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusChainGap
import all RKPilot.GeneralTableau.MatchedCommonBridgeInverseMesh

/-! R35. The true retained fixed-target phase supplies the
derivatives of every moving numerical node, including the moving
terminal. Neither differentiability of the count nor a derivative
limit of arbitrary test graphs is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

structure FixedRadiusRetainedNodeMotion {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h Kmesh L : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) : Prop where
  points : ∀ k≤N, HasDerivAt (p k) (deriv (p k) L) L
  base : ∀ k≤N, HasDerivAt (fun l=>(p k l).1) (deriv (fun l=>(p k l).1) L) L ∧
    |deriv (fun l=>(p k l).1) L|≤Kmesh*r*(p k L).1
  room : ∀ k≤N, ((p k L).1,L)∈comparatorRectangle U
  germ : ∀ k≤N, ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p k l).1,l)∈comparatorRectangle U
  gapColumn : ∀ k≤N, HasDerivWithinAt (movingFiniteError T f w r h (p k))
    (derivWithin (movingFiniteError T f w r h (p k)) (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L
  step : ∀ k<N, ∀ l,p k l=cell T (canonicalDatum ρ) w d (r^2) h (p (k+1) l,l)

/-- Read all moving nodes on the literal fixed-count inverse phase.
For the terminal the original arc upper radius, not an assumed
extension of the comparator, gives strict room. The center uses
the admitted target germ, including the zero face. -/
theorem actual_retained_fixed_radius_node_motion {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing}
    {d r h Kmesh Cl Cmult L t Claunch Mv η K C Csection : ℝ}
    {Pmap : State→State} {S V : Plane→ℝ} {σ : Plane→Plane}
    {a : ℝ→ℝ} {N : ℝ→ℕ} {E : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r)
    (room : 5*(h*r^2)≤U.δ/16)
    (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L))
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection Pmap S σ a N)
    (geom : ActualFlowComparatorGeometry U f w r)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L))
    (reg : ∀ i≤N L+1, ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1)
      (fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k)))
    (endData : let p := fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k)
      HermiteTerminalReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
        (Icc U.Llo U.Lhi) L (h*r) r (heightShift T) Claunch h Mv Kmesh U.δ (N L+1)
        (retainedHermiteCorrection V w (p (N L+1))) E) :
    FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L (N L+1)
      (fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k)) := by
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let p := fun k=>retainedMovingPoint q g (J-k)
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let ζ := fun k l=>(p k l).1
  let line := fun l : ℝ=>(g.phase ((q J b).1,l),l)
  have dl := fixed_target_phase_line g
  have atB : line L=b := Prod.ext g.atTarget rfl
  have atL (k : ℕ) : p k L=q (J-k) b := retained_moving_point_at g _
  have pD (k : ℕ) (_hk : k≤J) : HasDerivAt (p k) (deriv (p k) L) L := by
    have e := ((reg (J-k) (Nat.sub_le ..)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq L dl atB.symm
    change HasDerivAt (p k) _ L at e
    rw [e.deriv]
    exact e
  have zD (k : ℕ) (hk : k≤J) : HasDerivAt (ζ k) (deriv (ζ k) L) L := by
    have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L (pD k hk)
    change HasDerivAt (ζ k) (deriv (p k) L).1 L at e
    rw [e.deriv]
    exact e
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have zB (k : ℕ) (hk : k≤J) : |deriv (ζ k) L|≤Kmesh*r*ζ k L := by
    by_cases eq : k=J
    · subst k
      have a := endData.radiusRate
      change |derivWithin (fun l=>ζ J l/r) I L|≤Kmesh*r*(ζ J L/r) at a
      rw [((zD J le_rfl).div_const r).hasDerivWithinAt.derivWithin uid,abs_div,abs_of_pos rp,div_le_iff₀ rp] at a
      exact a.trans_eq (by field_simp [rp.ne'])
    · exact (chart.2.2.2 k (lt_of_le_of_ne hk eq)).1.targetDerivative.2
  have zRoom (k : ℕ) (hk : k≤J) : (ζ k L,L)∈D := by
    have e := fixed_radius_retained_node_room valid rp chart k hk
    exact ⟨⟨(by simpa only [zero_mul] using (le_div_iff₀ rp).mp e.1),
      (div_le_div_iff_of_pos_right rp).mp e.2⟩,hl⟩
  have zTerm : ζ J L=t := by
    change (p J L).1=t
    rw [atL,Nat.sub_self]
    exact radius_base w L t
  have near (k : ℕ) (hk : k≤J) : ∀ᶠ l in 𝓝[I] L,(ζ k l,l)∈D := by
    by_cases eq : k=J
    · subst k
      have δp := valid.1
      have tp : 0<ζ J L := by rw [zTerm]; linarith only [ht.1,δp]
      have up : ζ J L<U.δ := by
        rw [zTerm]
        linarith only [ht.2,(ad.arcs L hl).range.2,room,δp]
      have lo := continuousAt_const.eventually_lt (zD J le_rfl).continuousAt tp
      have hi := (zD J le_rfl).continuousAt.eventually_lt continuousAt_const up
      filter_upwards [self_mem_nhdsWithin,lo.filter_mono nhdsWithin_le_nhds,hi.filter_mono nhdsWithin_le_nhds] with l hl hp hu
      exact ⟨⟨hp.le,hu.le⟩,hl⟩
    · filter_upwards [(chart.2.2.2 k (lt_of_le_of_ne hk eq)).1.targetGerm] with l hm
      exact ⟨⟨hm.1.1,by linarith only [hm.1.2,valid.1]⟩,hm.2⟩
  have eD (k : ℕ) (hk : k≤J) : HasDerivWithinAt (movingFiniteError T f w r h (p k))
      (derivWithin (movingFiniteError T f w r h (p k)) I L) I L := by
    have hD := moving_shifted_flow_height_derivative (T:=T) (h:=h) geom (zRoom k hk) (near k hk)
      (zD k hk).hasDerivWithinAt
    have yD := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L (pD k hk)
    have e := (yD.hasDerivWithinAt.sub hD).div_const (r^2)
    change HasDerivWithinAt (movingFiniteError T f w r h (p k)) _ I L at e
    exact e.differentiableWithinAt.hasDerivWithinAt
  refine ⟨pD,fun k hk=>⟨zD k hk,zB k hk⟩,zRoom,near,eD,?_⟩
  intro k hk l
  have e := image_succ (T:=T) (J:=canonicalDatum ρ) (φ:=φ) (w:=w) (d:=d) (r:=r) (h:=h) (S:=S)
    (J-(k+1)) (line l)
  change q (J-(k+1)+1) (line l)=cell T (canonicalDatum ρ) w d (r^2) h (p (k+1) l,l) at e
  rw [show J-(k+1)+1=J-k by omega] at e
  exact e

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
