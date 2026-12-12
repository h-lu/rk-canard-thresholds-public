module
public import RKPilot.GeneralTableau.DotUniformRetainedRoots
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set AdmissionJets Physical ParallelWeightedTransport NumericRoot FlowLimit A06 FoldResidual BridgeDetuning MatchedCollar NumericRoot.Sharp
noncomputable section

/-- On one radius/step rectangle, the actual canonical continuous and
glued RK roots obey the sharper joint detuning difference. -/
theorem actual_uniform_canonical_root_error_of_retained_steps {ρ : Radii} {F : Family}
    (parent : ActualCanonicalUniformRetainedSteps (ρ:=ρ) F) :
    ∃ R> (0:ℝ), ∃ H> (0:ℝ), ∃ CW> (0:ℝ), ∃ Q> (0:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d> (0:ℝ),
      ∀ r∈Ioc 0 R, ∃ (f : Selection) (lfinal : ℝ),
        flowOK U φ (canonicalDatum ρ) r f ∧
        simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lfinal ∧
        ∀ (θ : F.Param) (h : ℝ), h∈Ioc 0 H →
          ∃ (S : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) (mfinal : ℝ),
          let m := gluedSelection (F.atParam θ) (canonicalDatum ρ) φ U d r h S a N
          simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) mfinal ∧
          |mfinal-lfinal| ≤ Q*h^2*r^5 := by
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
  let rates := actualFiniteRates U' Cjet valid' Cjetp.le
  obtain ⟨Q,Qp,estimate⟩ := actual_canonical_root_difference_small_radius (b:=rates) valid'.1
    C27 Cjet Kflow Csection Cpar Kseed Bt Bmix Mv K Csharp Γ Qmax Couter CW CWp.le
  refine ⟨min (min R R') 1,lt_min (lt_min Rp R'p) zero_lt_one,min H H',lt_min Hp H'p,
    CW,CWp,Q,Qp,U',φ,d,dp,?_⟩
  intro r hr
  have hr0 : r ≤ min R R' := hr.2.trans (min_le_left ..)
  obtain ⟨Sf,f,refg,g,lf,hflow,henh,refs,flowWin,flowRoot,steps⟩ :=
    select r ⟨hr.1,hr0.trans (min_le_left ..)⟩
  refine ⟨f,lf,hflow,flowRoot,?_⟩
  intro θ h hh
  obtain ⟨V,corr,S,σ,a,N,dat⟩ := steps θ
  have dh : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  let T := F.atParam θ
  have herm (w : Wing) := same_completed_hermite_center_criterion valid' Cjetp.le (dat h dh w).hermite
  obtain ⟨L,hL,hLzero,out⟩ := root (ρ:=ρ) (hr0.trans (min_le_right ..))
    hh.1 (hh.2.trans (min_le_right ..)) flowWin (fun w=>S w h) (fun w=>a w h) (fun w=>N w h) herm
  have hc : center (canonicalDatum ρ) = 0 := (canonical_center_and_coefficient_zero T).1
  have hlf : |lf/r^2| ≤ CW*r := by simpa only [inWindow, hc, sub_zero] using flowRoot.1.1
  have heq : r^2*(lf/r^2) = lf := by field_simp [ne_of_gt hr.1]
  have hf : detuningSplit f r (lf/r^2) = 0 := by
    simpa only [detuningSplit, heq] using flowRoot.1.2
  have err := estimate (ρ:=ρ) (T:=T) (φ:=φ) (d:=d) (hr.2.trans (min_le_right ..))
    hh.1 flowWin (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
    (fun w X hX => (herm w X hX).2) (lf/r^2) L hlf (abs_le.mpr ⟨by simpa only [neg_mul] using hL.1, hL.2⟩) hf hLzero
  exact ⟨fun w=>S w h,fun w=>a w h,fun w=>N w h,r^2*L,out,by simpa only [heq] using err⟩

/-- The uniform actual canonical estimate from the original radius and tableau-family inputs. -/
theorem theorem_a_canonical_uniform_root_error {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ∃ R> (0:ℝ), ∃ H> (0:ℝ), ∃ CW> (0:ℝ), ∃ Q> (0:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d> (0:ℝ),
      ∀ r∈Ioc 0 R, ∃ (f : Selection) (lfinal : ℝ),
        flowOK U φ (canonicalDatum ρ) r f ∧
        simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lfinal ∧
        ∀ (θ : F.Param) (h : ℝ), h∈Ioc 0 H →
          ∃ (S : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) (mfinal : ℝ),
          let m := gluedSelection (F.atParam θ) (canonicalDatum ρ) φ U d r h S a N
          simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) mfinal ∧
          |mfinal-lfinal| ≤ Q*h^2*r^5 :=
  actual_uniform_canonical_root_error_of_retained_steps
    (actual_uniform_retained_steps_of_hessian (theorem_a_ii_ambient_bridge_corrected_hessian_with_room hΩ F))
