module
public import RKPilot.GeneralTableau.MatchedCommonBridgePhaseTransport
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeLaunch

/-! The ordered stack and section readout are attached to the exact
R19 incoming phase and its first-entry predecessors. The section
point is obtained by varying that phase on its whole closed arc,
not by requiring an individual discrete orbit to hit zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem canonical_bridge_center_change {ρ : Radii} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
    {L C : ℝ} (δp : 0<U.δ) (C0 : 0≤C)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2) :
    CenterChange (canonicalDatum ρ) φ U w L C := by
  have g (u : ℝ) (hu : u∈Ioc 0 U.δ) : collarGamma (canonicalDatum ρ) φ (base w L u)= -(1/2) := by
    have ax : |(base w L u).1|=u := by cases w <;> simp [base,outward,abs_of_pos hu.1]
    have nz : (base w L u).1≠0 := by intro e; rw [e,abs_zero] at ax; linarith only [ax,hu.1]
    exact canonical_bridge_gamma curve (ax.trans_lt (by linarith only [hu.2,δp])) nz
  intro u hu t ht
  rw [g u hu,g t ht,sub_self,abs_zero]
  positivity

/-- Retain the actual first-entry predecessor for each phase of
the ordered stack. Its entry-to-phase and phase-to-section
orbits concatenate without resetting either physical coordinate. -/
def SameCompletedSectionData {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ) (U : Uniform)
    (w : Wing) (d r h K C Csection : ℝ) (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane) : Prop :=
  ∀ L∈Icc U.Llo U.Lhi,
    ∃ a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)),
      a=completedOutwardRadius σ w L (3*U.δ/4) ∧
      completedInwardRadius P S w L a=3*U.δ/4 ∧
      JetTube T (canonicalDatum ρ) φ U w d r h L K C ∧
      ∃ N>0, SectionArc T (canonicalDatum ρ) φ U w d r h L Csection S a N ∧
        ∀ t∈Icc (3*U.δ/4) a,
          ∃ M : ℕ, let u := fun i=>(completedOutwardRadius σ w L)^[i] t
          let p := fun s=>collarGraphPoint φ (r^2) S (base w L s)
          (base w L (u M)).1∈collarFirstEntry U w r h ∧
          2*U.δ<u (M+1) ∧
          (∀ i≤M, u i∈Icc (U.δ/2) (2*U.δ)) ∧
          orbit T (canonicalDatum ρ) d r h L w (p (u M)) M=p t ∧
          (∀ i<M, ∀ y,
            branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h (p (u (i+1))) y ↔
              y=p (u i)) ∧
          ∀ i≤N+1, orbit T (canonicalDatum ρ) d r h L w (p (u M)) (M+i)=
            arcPoint T (canonicalDatum ρ) φ w d r h L S i t

/-- The given R19 launch, its actual inverse and its physical
retention give the unique section phase by the phase-tangent and
common-interval arguments. No old CollarChoice/SectionArc
existential is invoked. -/
theorem section_from_same_completed_bridge {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {d r h K C B G : ℝ}
    (rp : 0<r) (hp : 0<h) (δp : 0<U.δ) (Cp : 0≤C) (Bp : 1≤B)
    (cap : 8*C+4≤B) (growth : 16*(2*C+1)≤G)
    (small : C*r*(1+B+G)^2≤1) (mesh : h*r≤1/2) (kr : K*r≤1/128)
    (room : 3*(h*r^2)≤U.δ/8)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (reg : ContDiff ℝ 1 S)
    (slope : ∀ z∈collar U.δ w×ˢ Icc U.Llo U.Lhi, |axisPartial (1,0) S z|≤B)
    (cells : ∀ L∈Icc U.Llo U.Lhi, JetTube T (canonicalDatum ρ) φ U w d r h L K C)
    (data : SameCompletedBridgeData (ρ:=ρ) T φ U w d r h K P S σ) :
    SameCompletedSectionData (ρ:=ρ) T φ U w d r h K C (C*(1+B+G)+B+3*G+C) P S σ := by
  intro L hL
  obtain ⟨a,range,ea,seam,entries⟩ := data L hL
  obtain ⟨li,ri⟩ := actual_radial_inverse (w:=w) (L:=L) left right frozen
  have exacte : a=completedOutwardRadius σ w L (3*U.δ/4) := by rw [←ea,li]
  have Gp : 0≤G := by linarith only [growth,Cp]
  have launch (t : ℝ) (ht : t∈Icc (3*U.δ/4) a) :
      bridgePhaseTangent (arcCoordinates T (canonicalDatum ρ) φ w d r h L S 0) t (bridgeSlopeAllowance B G r t) := by
    have tb : t≤U.δ := by linarith only [ht.2,range.2,room,δp]
    have zt : base w L t∈collar U.δ w×ˢ Icc U.Llo U.Lhi := by
      refine ⟨?_,hL⟩
      cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;>
        constructor <;> linarith only [ht.1,tb,δp]
    exact actual_bridge_launch_tangent rp Gp (reg.differentiable (by decide) _) (slope _ zt)
  have ret (t : ℝ) (ht : t∈Icc (3*U.δ/4) a) : ∃ M>0,
      Retained T (canonicalDatum ρ) φ U w d r h L K (collarGraphPoint φ (r^2) S (base w L t)) M := by
    obtain ⟨M,first,exit,inside,chain,edges,N,Np,kept,last,concat⟩ := entries t ht
    exact ⟨N,Np,kept⟩
  obtain ⟨N,Np,sec⟩ := section_of_same_retained_interval rp hp δp Cp Bp cap growth small mesh kr room
    range seam launch ret (canonical_bridge_center_change δp Cp curve) (cells L hL)
  refine ⟨a,range,exacte,ea,cells L hL,N,Np,sec,?_⟩
  intro t ht
  obtain ⟨M,first,exit,inside,chain,edges,Q,Qp,kept,last,concat⟩ := entries t ht
  exact ⟨M,first,exit,inside,chain,edges,fun i _=>concat i⟩

/-- Explicit section readback from the physical first-entry
predecessor of the unique phase, not an exact-zero assertion
for a prescribed single discrete orbit. -/
theorem same_completed_section_entry_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {d r h K C Csection L : ℝ}
    (data : SameCompletedSectionData (ρ:=ρ) T φ U w d r h K C Csection P S σ)
    (hL : L∈Icc U.Llo U.Lhi) :
    ∃ a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)), ∃ N>0,
      SectionArc T (canonicalDatum ρ) φ U w d r h L Csection S a N ∧
      ∃ t∈Icc (3*U.δ/4) a, (arcPoint T (canonicalDatum ρ) φ w d r h L S (N+1) t).1=0 ∧
        ∃ M : ℕ, let u := (completedOutwardRadius σ w L)^[M] t
        (base w L u).1∈collarFirstEntry U w r h ∧
        orbit T (canonicalDatum ρ) d r h L w (collarGraphPoint φ (r^2) S (base w L u)) (M+(N+1))=
          (0,(arcPoint T (canonicalDatum ρ) φ w d r h L S (N+1) t).2) := by
  obtain ⟨a,range,ea,back,cells,N,Np,sec,entries⟩ := data L hL
  obtain ⟨t,⟨ht,hit⟩,unique⟩ := sec.phase
  obtain ⟨M,ent,exit,inside,chain,edges,concat⟩ := entries t ht
  refine ⟨a,range,N,Np,sec,t,ht,hit,M,ent,?_⟩
  exact (concat (N+1) le_rfl).trans (Prod.ext hit rfl)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
