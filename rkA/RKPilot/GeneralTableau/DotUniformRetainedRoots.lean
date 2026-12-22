module
public import RKPilot.GeneralTableau.DotUniformRetainedSteps
public import RKPilot.GeneralTableau.DotCanonicalWindowCapture
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set AdmissionJets Physical ParallelWeightedTransport NumericRoot FlowLimit A06 FoldResidual BridgeDetuning MatchedCollar NumericRoot.Sharp
noncomputable section

/-- Pick one radius/step rectangle for the actual canonical continuous
and glued RK roots over the original compact family. This does not
assert a higher-order expansion for a general noncanonical datum. -/
theorem actual_uniform_canonical_roots_of_retained_steps {ρ : Radii} {F : Family}
    (parent : ActualCanonicalUniformRetainedSteps (ρ:=ρ) F) :
    ∃ R> (0:ℝ), ∃ H> (0:ℝ), ∃ CW> (0:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d> (0:ℝ),
      ∀ r∈Ioc 0 R, ∃ (f : Selection) (lfinal : ℝ),
        flowOK U φ (canonicalDatum ρ) r f ∧
        simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lfinal ∧
        ∀ (θ : F.Param) (h : ℝ), h∈Ioc 0 H →
          ∃ (S : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) (mfinal : ℝ),
          let m := gluedSelection (F.atParam θ) (canonicalDatum ρ) φ U d r h S a N
          simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) mfinal := by
  classical
  unfold ActualCanonicalUniformRetainedSteps at parent
  obtain ⟨R,Rp,H,Hp,CW,CWp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,H₀,hH,Kref,Kref1,Ktime,Ktime1,
    γ,γp,Av,Avp,Aj,Ajp,Mv,Mvp,K,Kp,η,ηp,Ccell,Ccellp,Csection,Csectionp,Cpar,Cparp,Kseed,Kseedp,
    C27,C27p,Cjet,Cjetp,Kflow,Kflowp,Bt,Bt1,Bmix,Bmix1,Csharp,Csharpp,Γ,Γp,Qmax,Qmaxp,Couter,Couterp,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,buf,sat,b,room,valid,valid',blo,bhi,bdec,bloss,crit,region,graph,lo,hi,curve,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  obtain ⟨_,f0,_,_,_,_,_,_,win,_,_⟩ := select R ⟨Rp,le_rfl⟩
  have margin : 0 < actualFlowCenterLower U'*CW-15/U'.δ^2 := sub_pos.mpr win.margin
  obtain ⟨R',R'p,H',H'p,root⟩ := actual_glued_uniform_root_from_retained_criterion valid' (actualFiniteRates U' Cjet valid' Cjetp.le)
    C27 Cjet Kflow Csection Cpar Kseed Bt Bmix Mv K Csharp Γ Qmax Couter CW CWp margin
  refine ⟨min R R',lt_min Rp R'p,min H H',lt_min Hp H'p,CW,CWp,U',φ,d,dp,?_⟩
  intro r hr
  obtain ⟨Sf,f,refg,g,lf,hflow,henh,refs,flowWin,flowRoot,steps⟩ :=
    select r ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨f,lf,hflow,flowRoot,?_⟩
  intro θ h hh
  obtain ⟨V,corr,S,σ,a,N,dat⟩ := steps θ
  have dh : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  obtain ⟨L,_,_,out⟩ := root (ρ:=ρ) (hr.2.trans (min_le_right ..))
    hh.1 (hh.2.trans (min_le_right ..)) flowWin (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
    (fun w=>same_completed_hermite_center_criterion valid' Cjetp.le (dat h dh w).hermite)
  exact ⟨fun w=>S w h,fun w=>a w h,fun w=>N w h,r^2*L,out⟩
