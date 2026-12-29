module
public import RKPilot.GeneralTableau.MatchedCommonHermiteQuadratureSum
import all RKPilot.GeneralTableau.MatchedCommonActualFiniteDetuning
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonShiftedFlowAlignedSource

/-! R30. Read the R28 moving finite-factor and comparator-source
derivatives on the exact R29 center chart. The section phase is
unique on its ordered arc; two local inverse charts of the same
phase have the same germ, even if the stopping count changes
between different base parameters. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit ActualDetuningReadback NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

theorem target_chart_phase_germ_unique {q : Plane→Plane} {b : Plane}
    (g k : TargetChart q b) :
    g.phase=ᶠ[𝓝 (target q b)] k.phase := by
  let c := target q b
  let line := fun p : Plane=>(k.phase p,p.2)
  have atC : line c=b := Prod.ext k.atTarget rfl
  have cont : ContinuousAt line c := k.smooth.continuousAt.prodMk continuousAt_snd
  have near : Tendsto line (𝓝 c) (𝓝 b) := atC ▸ cont.tendsto
  filter_upwards [near.eventually g.left,k.right] with p hp hq
  change g.phase (target q (line p))=(line p).1 at hp
  have eq : target q (line p)=p := Prod.ext hq rfl
  rw [eq] at hp
  exact hp

theorem retained_moving_point_germ_unique {q : ℕ→Plane→Plane} {b : Plane} {j : ℕ}
    (g k : TargetChart (q j) b) (i : ℕ) :
    retainedMovingPoint q g i=ᶠ[𝓝 b.2] retainedMovingPoint q k i := by
  let c := target (q j) b
  let line := fun l : ℝ=>((q j b).1,l)
  have atB : line b.2=c := rfl
  have near : Tendsto line (𝓝 b.2) (𝓝 c) := atB ▸
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  filter_upwards [near.eventually (target_chart_phase_germ_unique g k)] with l hl
  unfold retainedMovingPoint
  change q i (g.phase (line l),l)=q i (k.phase (line l),l)
  rw [hl]

/-- A fixed-target inverse section chart cannot select another phase
of the same ordered retained cell. -/
theorem same_completed_center_phase_unique {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h K C Csection L : ℝ}
    {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (rp : 0<r) (hp : 0<h)
    (arc : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    {t s : ℝ} (ht : t∈Icc (3*U.δ/4) (a L)) (hs : s∈Icc (3*U.δ/4) (a L))
    (zt : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (zs : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) s).1=0) : t=s := by
  let j := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  have a : (q j (t,L)).1=0 := by change outward w * _=0; rw [zt,mul_zero]
  have b : (q j (s,L)).1=0 := by change outward w * _=0; rw [zs,mul_zero]
  have ord := (same_completed_stack rp hp arc).ordered j le_rfl
  apply le_antisymm
  · by_contra! e
    have u := ord hs ht e
    change (q j (s,L)).1<(q j (t,L)).1 at u
    linarith only [a,b,u]
  · by_contra! e
    have u := ord ht hs e
    change (q j (t,L)).1<(q j (s,L)).1 at u
    linarith only [a,b,u]

/-- The actual common-target edge law and the entire source
derivative readback are local in the target germ. -/
theorem aligned_edge_target_germ {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h Cl Kmesh L : ℝ} {p q : Plane} {t u : ℝ→ℝ}
    (same : t=ᶠ[𝓝 L] u)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q u) :
    AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q t := by
  let I := Icc U.Llo U.Lhi
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (t l,l)
  let η := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (u l,l)
  have atL := same.eq_of_nhds
  have td : deriv t L=deriv u L := same.deriv_eq
  have se : ξ=ᶠ[𝓝 L] η := same.mono fun l hl=>by unfold ξ η; rw [hl]
  have sa : ξ L=η L := se.eq_of_nhds
  have sx : (fun l=>ξ l/r)=ᶠ[𝓝 L] fun l=>η l/r := se.mono fun l hl=>by change ξ l/r=η l/r; rw [hl]
  refine ⟨edge.numericalStep,edge.numericalRoom,edge.numericalSource,edge.targetRoom,
    atL.trans edge.targetAt,?_,?_,?_,?_⟩
  · rw [td]
    exact ⟨edge.targetDerivative.1.congr_of_eventuallyEq same,edge.targetDerivative.2⟩
  · filter_upwards [same.filter_mono nhdsWithin_le_nhds,edge.targetGerm] with l e h
    rwa [e]
  · simpa only [atL] using edge.source
  · dsimp only
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (η L,L)
    have src := edge.derivative
    dsimp only at src
    change HasDerivWithinAt ξ ((deriv t L-(fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h)
      (comparatorRectangle U) (ξ L,L)) (0,1))/(fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h)
      (comparatorRectangle U) (ξ L,L)) (1,0)) I L ∧
      |derivWithin (fun l=>ξ l/r) I L|≤2*Kmesh*r*(q.1/r)+2*Cl*h*r^2
    rw [td,sa,sx.derivWithin_eq_of_nhds]
    exact ⟨src.1.congr_of_eventuallyEq (se.filter_mono nhdsWithin_le_nhds) sa,src.2⟩

/-- The literal R29 retained chain has the R28 actual local moving
edge data and the derivative of its finite multiplier. No arbitrary
regularity of the stopping-count function is required. -/
def ActualHermiteChartData {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h Cl Kmesh Cmult L : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) : Prop :=
  let I := Icc U.Llo U.Lhi
  let z := fun k=>(p k L).1/r
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  z 0=0 ∧ (∀ k≤N,0≤z k) ∧
  (∀ k<N,z (k+1)-z k∈Icc (h*r/8) (3*(h*r))) ∧
  ∀ k<N,
    AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p (k+1) L) (p k L) (fun l=>(p k l).1) ∧
    HasDerivWithinAt (M k) (derivWithin (M k) I L) I L ∧
    |derivWithin (M k) I L|≤Cmult*h*r^2*(6+z (k+1))^3

set_option maxHeartbeats 4500000 in
theorem same_completed_hermite_chart_data {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Cjet Kflow Csection Cpar Kseed Couter η K C L t : ℝ}
    {f : Selection} {Pmap : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (rp : 0<r) (hp : 0<h)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection Pmap S σ a N)
    (finite : SameCompletedFiniteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N)
    (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L)) :
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
    ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1)
      (fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k)) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let j := N L+1
  let p := fun k=>retainedMovingPoint q g (j-k)
  let I := Icc U.Llo U.Lhi
  obtain ⟨s,hs,zs,g',_,_,_,nodes,uz,mesh,edges⟩ := finite.detuning.center L hl
  have eq := same_completed_center_phase_unique rp hp (ad.arcs L hl) ht hs zero zs
  subst s
  let p' := fun k=>retainedMovingPoint q g' (j-k)
  have germ (k : ℕ) : p k=ᶠ[𝓝 L] p' k := retained_moving_point_germ_unique g g' _
  have atL (k : ℕ) : p k L=q (j-k) (t,L) := retained_moving_point_at g _
  have atL' (k : ℕ) : p' k L=q (j-k) (t,L) := retained_moving_point_at g' _
  unfold ActualHermiteChartData
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change (p 0 L).1/r=0
    rw [atL,Nat.sub_zero,uz,zero_div]
  · intro k hk
    change 0≤(p k L).1/r
    rw [atL]
    exact div_nonneg (nodes _ (Nat.sub_le ..)) rp.le
  · intro k hk
    change (p (k+1) L).1/r-(p k L).1/r∈Icc _ _
    rw [atL,atL]
    have e := mesh (j-(k+1)) (by omega : j-(k+1)<j)
    rw [show j-(k+1)+1=j-k by omega] at e
    exact e
  · intro k hk
    have e := edges (j-(k+1)) (by omega : j-(k+1)<j)
    dsimp only at e
    rw [show j-(k+1)+1=j-k by omega] at e
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
    have e' : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p' (k+1) L) (p' k L) (fun l=>(p' k l).1) ∧
        MovingFiniteRecurrence (ρ:=ρ) T U f w d r h Cmult L (p' (k+1)) (p' k) := e
    have tg : (fun l=>(p k l).1)=ᶠ[𝓝 L] fun l=>(p' k l).1 := (germ k).mono fun l hl=>congrArg Prod.fst hl
    have edge := aligned_edge_target_germ tg e'.1
    rw [←(germ (k+1)).eq_of_nhds,←(germ k).eq_of_nhds] at edge
    let M := movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
    let M' := movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p' (k+1)) (p' k)
    have mg : M=ᶠ[𝓝 L] M' := by
      filter_upwards [germ (k+1),germ k] with l h1 h2
      unfold M M' movingFiniteMultiplier movingAlignedSource
      rw [h1,h2]
    have dm := mg.derivWithin_eq_of_nhds (s:=I)
    have d := e'.2.multiplier
    change HasDerivWithinAt M' (derivWithin M' I L) I L ∧
      |derivWithin M' I L|≤Cmult*h*r^2*(6+(p' (k+1) L).1/r)^3 at d
    have dp : HasDerivWithinAt M (derivWithin M I L) I L := by
      rw [dm]
      exact d.1.congr_of_eventuallyEq (mg.filter_mono nhdsWithin_le_nhds) mg.eq_of_nhds
    have bd : |derivWithin M I L|≤Cmult*h*r^2*(6+(p (k+1) L).1/r)^3 := by
      rw [dm,(germ (k+1)).eq_of_nhds]
      exact d.2
    exact ⟨edge,dp,bd⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
