module
public import RKPilot.GeneralTableau.MatchedCollarTransitionFlow
public import RKPilot.GeneralTableau.MatchedCollarCanonicalTransition
public import RKPilot.GeneralTableau.MatchedCollarTransitionNoQuadratic

/-! The quadratic defect on the actual zero-step invariant reference
of the admitted RK construction. A canonical normalized datum suffices
to rule out automatic cancellation on the whole old completion.
The transition is outside, not a replacement for, the physical
first-entry boundary. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
  EnhancedFlow OverlapOrbit ActualDetuningReadback
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A strictly positive quadratic jet gives genuine two-sided order h²
bounds at positive steps. The time neighbourhood need not be uniform
in radius or tableau. -/
theorem positive_quadratic_window {f : ℝ→ℝ} {q β H : ℝ}
    (Hp : 0<H) (bp : 0<β) (qbound : 2*β≤q)
    (jet : TimeJet2 f 0 0 (2*q)) :
    ∃ H' > 0, H'≤H ∧ ∀ h ∈ Ioc 0 H', β*h^2≤f h ∧ f h≤(q+β)*h^2 := by
  have est := (timeJet2_littleO jet).bound bp
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp est
  let H' := min H (ε/2)
  have H'p : 0<H' := lt_min Hp (half_pos ep)
  refine ⟨H',H'p,min_le_left ..,?_⟩
  intro h hh
  have mem : h ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh.1]
    exact (hh.2.trans (min_le_right ..)).trans_lt (half_lt_self ep)
  have bd := near mem
  change ‖f h-h*0-h^2*q‖≤β*‖h^2‖ at bd
  rw [mul_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)] at bd
  obtain ⟨lo,hi⟩ := abs_le.mp bd
  constructor
  · nlinarith only [lo,mul_le_mul_of_nonneg_right qbound (sq_nonneg h)]
  · linarith only [hi,show (q+β)*h^2=h^2*q+β*h^2 by ring]

set_option maxHeartbeats 3000000 in
/-- The accepted high-jet admission construction, with its actual
common completion retained, has a genuinely nonzero quadratic
on-graph defect at a fixed outer transition of each wing for the
canonical member of the frozen fold class.

The physical map is still gluedSelection with its actual full mapOK
laws, original section mesh, unchanged geometry, enhanced flow and
universal root comparison. The flow is chosen before theta and h.
The lower bound concerns the completed chart tested on that very
flow graph, at an exterior transition point. No failure of the
matched estimate on the physical first-entry set is asserted. -/
theorem theorem_a_ii_actual_cutoff_quadratic_obstruction {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    let J := canonicalDatum ρ
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ P_root > (0:ℝ), ∃ Q_root > (0:ℝ),
      ∃ κ_root > (0:ℝ), ∃ c_root > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ A ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ W ≥ (1:ℝ),
      ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ Q_seed ≥ (1:ℝ), ∃ ℓ > (0:ℝ), ∃ B > (0:ℝ),
      ∃ B_pair > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ B_enh > (0:ℝ), ∃ ℓ_enh > (0:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d > (0:ℝ), ∃ P ≥ (1:ℝ),
      ∃ completion : TransitionCompletion U, ∃ x : Wing→ℝ,
      let U' := bridgeAdmissionGeometry U (P+max B D)
      U.valid ∧ U'.valid ∧ U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
      U'.driftLo=1/16 ∧ U'.driftHi=3 ∧ critical J U' φ ∧
      (0:ℝ) ∈ Icc U'.Llo U'.Lhi ∧
      (∀ t, |t|≤3*U.δ → φ t=t^2) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U'.Llo U'.Lhi, ∀ p∈U'.stageRegion,
        coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Ioo U'.Llo U'.Lhi) ∧
      (∀ w, 2*U.δ < |x w| ∧ |x w|≤5*U.δ/2 ∧ w.sign*x w<0 ∧
        completion.χ w (x w,0)=1/2 ∧ 0<canonicalTransitionCoeff w completion.κ (x w)) ∧
      ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection),
        flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
        (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
          f.m w=(fun x L => φ x+r^2*Sf w (x,L))) ∧
        (∀ w, TransitionReferenceWing F J φ U w d r B completion (Sf w)) ∧
        (∀ w, canonicalTransitionCoeff w completion.κ (x w)/2 ≤
          transitionQuadratic J φ w (r^2) (completion.χ w) (Sf w) (x w,0)) ∧
        (∀ θ : F.Param, ∃ Hθ>0, Hθ≤H ∧ ∀ h∈Ioc 0 H,
          ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane) (a : Wing→ℝ→ℝ)
            (N : Wing→ℝ→ℕ) (y : Wing→ℝ→ℝ),
            let T := F.atParam θ
            let m := gluedSelection T J φ U d r h S a N
            mapOK U' φ J T r h m ∧
            (∀ w, HighBridgeSeed T J φ U w d r h A E M W C K Q_seed ℓ B
                (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N w L+1, ∀ t∈Icc (3*U.δ/4) (a w L),
                let p := point T J φ w d r h (S w) i (t,L)
                p=(p.1,m.paste U.δ w p.1 L)) ∧
              (∀ L∈Icc U.Llo U.Lhi, m.u w 0 L=y w L) ∧
              ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a w L), ∀ i≤N w L+1,
                let q := scaledPhase T J φ w d r h (S w) i
                ∃ ch : TargetChart q (t,L), ContDiffAt ℝ 7 ch.phase (target q (t,L)) ∧
                  ContDiffAt ℝ 7 ch.height (target q (t,L)) ∧
                  ∀ k≤7, ‖iteratedFDeriv ℝ k ch.height (target q (t,L))‖≤D) ∧
            (∀ w z, |S w z-Sf w z|≤B_pair*h) ∧
            (∀ w, ∃ C₀ M₀ B₀ B₂ : ℝ, ∃ Q₀ E₀ P₀ D₀,
              actualNumericalCollar T J φ U w d (r^2) h completion.strip completion.κ C₀ ℓ M₀ B₀ B₂
                completion.strip_one (completion.χ w) Q₀ E₀ P₀ D₀ (S w) (e w) ∧
              CompletedFirstOrder E₀ P₀ (blendedRate J φ w (r^2) completion.κ (completion.χ w))
                (r^2) h completion.strip completion.firstCost ∧
              let z := (x w,(0:ℝ))
              let err := P₀ z (Sf w z)-Sf w (E₀ (Sf w z) z)
              err=completedGraphResidual T J φ w d (r^2) completion.κ (completion.χ w) (Sf w) z h ∧
              (h≤Hθ → canonicalTransitionCoeff w completion.κ (x w)/4*h^2≤err ∧
                err≤(transitionQuadratic J φ w (r^2) (completion.χ w) (Sf w) z+
                  canonicalTransitionCoeff w completion.κ (x w)/4)*h^2 ∧
                (∀ D₀≥(0:ℝ), ∀ t∈Ioc 0 1, h=t^3 →
                  globalQuadraticResidualBudget D₀ B completion.firstCost completion.κ (r^2)*t <
                    canonicalTransitionCoeff w completion.κ (x w)/4 →
                  ∃ u : ℝ, |u-x w|≤transitionComparisonRadius completion.firstCost (r^2) t ∧
                    D₀*h^2 < |S w (u,0)-Sf w (u,0)|)))) ∧
        (∀ f₀, flowOK U' φ J r f₀ →
          ∃ lamf, simple J f₀ r CW c_root lamf ∧
            ∀ θ : F.Param, ∀ h∈Ioc 0 H, ∀ m, mapOK U' φ J (F.atParam θ) r h m →
              ∃ lamm, simple J m r CW c_root lamm ∧
                |lamm-lamf-coefficient J (F.atParam θ)*h^2*r^4|≤
                  P_root*h^2*r^5+(Q_root/r)*Real.exp (-κ_root/r^2)) := by
  classical
  let J := canonicalDatum ρ
  let G : Set (Data ρ) := {J}
  have hj : J∈G := Set.mem_singleton _
  obtain ⟨R,Rp,H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,
    B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,U,φ,d,dp,P,P1,completion,valid,valid',region,graph,lo,hi,
    crit,critBuffer,curve,dom,win,select⟩ :=
    uniform_transition_flow_on_common_geometry hΩ (canonicalDatum_normalized ρ) F
  let U' := bridgeAdmissionGeometry U (P+max B D)
  have center0 : center J=0 := by simp [J,canonicalDatum,center]
  have hl : (0:ℝ)∈Icc U.Llo U.Lhi := by
    have win0 := win J hj R ⟨Rp,le_rfl⟩ 0 (by rw [center0,sub_zero,abs_zero]; positivity)
    exact ⟨win0.1.le,win0.2.le⟩
  choose x point using fun w => outer_cutoff_half valid w (completion.cut w) hl
  let γ := fun w => canonicalTransitionCoeff w completion.κ (x w)
  let Cq := fun w => canonicalTransitionBudget (x w) completion.strip B completion.comparison
  have γp (w : Wing) : 0<γ w := canonicalTransitionCoeff_pos completion.κ_pos (point w).2.2.1
  have Cqp (w : Wing) : 0<Cq w :=
    canonicalTransitionBudget_pos (zero_le_one.trans completion.strip_one) Bp.le completion.comparison_nonneg
  let bound := fun w => γ w/(2*Cq w)
  have boundp (w : Wing) : 0<bound w := by dsimp [bound]; exact div_pos (γp w) (mul_pos (by norm_num) (Cqp w))
  let R' := min R (min 1 (min (bound .attracting) (bound .repelling)))
  have Rp' : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min (boundp _) (boundp _)))
  have inR {r : ℝ} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have shrink (w : Wing) : R'≤bound w := by
    apply (min_le_right R _).trans
    apply (min_le_right 1 _).trans
    cases w <;> first | exact min_le_left .. | exact min_le_right ..
  have pointHalf (w : Wing) : completion.χ w (x w,0)=1/2 := (point w).2.2.2
  refine ⟨R',Rp',H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,B,Bp,
    Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,U,φ J,d,dp,P,P1,completion,x,valid,valid',region,graph,lo,hi,
    crit J hj,hl,?_,fun r hr => dom r (inR hr),fun r hr => win J hj r (inR hr),
    fun w => ⟨(point w).1,(point w).2.1,(point w).2.2.1,pointHalf w,γp w⟩,?_⟩
  · intro t ht
    have eq := critBuffer J hj t ht
    rw [show J=canonicalDatum ρ from rfl,canonical_parts] at eq
    linarith
  intro r hr
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨Sf,f,hflow,henh,data,ref,maps,roots,numroots⟩ := select J hj r (inR hr)
  have lower (w : Wing) : γ w/2≤transitionQuadratic J (φ J) w (r^2) (completion.χ w) (Sf w) (x w,0) := by
    have est := canonical_transition_coefficient_estimate valid hr.1 r1 Bp.le (critBuffer J hj)
      (point w).2.2.1 (pointHalf w) (ref w)
    have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
    have b := (le_div_iff₀ (show 0<2*Cq w from mul_pos (by norm_num) (Cqp w))).mp ((r2.trans hr.2).trans (shrink w))
    change |transitionQuadratic J (φ J) w (r^2) (completion.χ w) (Sf w) (x w,0)-γ w|≤Cq w*r^2 at est
    exact le_of_sub_nonneg (by linarith only [(abs_le.mp est).1,b])
  refine ⟨Sf,f,hflow,henh,data,ref,lower,?_,roots⟩
  intro θ
  have windows (w : Wing) :=
    positive_quadratic_window Hp (show 0<γ w/4 from div_pos (γp w) (by norm_num))
      (show 2*(γ w/4)≤transitionQuadratic J (φ J) w (r^2) (completion.χ w) (Sf w) (x w,0) by
        linarith only [lower w])
      ((ref w).timeJet θ (x w,0) (by rw [pointHalf]; norm_num))
  choose H_w Hwp Hle Hbounds using windows
  let Hθ := min (H_w .attracting) (H_w .repelling)
  have Hθp : 0<Hθ := lt_min (Hwp _) (Hwp _)
  have Hθw (w : Wing) : Hθ≤H_w w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  refine ⟨Hθ,Hθp,(Hθw .attracting).trans (Hle _),?_⟩
  intro h hh
  obtain ⟨S,e,a,N,y,hm,hseed,pair,charts⟩ := maps θ h hh
  refine ⟨S,e,a,N,y,hm,hseed,pair,?_⟩
  intro w
  obtain ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,actual,first⟩ := charts w
  refine ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,actual,first,?_⟩
  have eq := literal_completed_graph_residual actual.location.chart (x w,0) ((ref w).strip _)
  refine ⟨eq,?_⟩
  intro hs
  have pos := Hbounds w h ⟨hh.1,hs.trans (Hθw w)⟩
  have pos' : γ w/4*h^2≤P₀ (x w,0) (Sf w (x w,0))-Sf w (E₀ (Sf w (x w,0)) (x w,0)) ∧
      P₀ (x w,0) (Sf w (x w,0))-Sf w (E₀ (Sf w (x w,0)) (x w,0))≤
        (transitionQuadratic J (φ J) w (r^2) (completion.χ w) (Sf w) (x w,0)+γ w/4)*h^2 := by
    rw [eq]; exact pos
  refine ⟨pos'.1,pos'.2,?_⟩
  intro D₀ D0 t ht he small
  have act := completed_quadratic_forces_graph_discrepancy (t := t) ht.1 ht.2 (sq_nonneg r)
    completion.κ_pos Bp.le D0 (zero_le_one.trans completion.firstCost_one)
    (by simpa only [he] using actual)
    (by simpa only [he] using first)
    (hseed w).1.joint (ref w).joint (ref w).strip (x w,0)
    (by simpa only [he] using pos'.1) small
  simpa only [he] using act


set_option maxHeartbeats 2200000 in
/-- For a single already chosen family of full admitted maps, no
uniform quadratic-in-step comparison of the divided collars is
possible in any neighbourhood of either selected outer transition.
The violating base can be taken in the actual cutoff transition,
on L=0, at arbitrarily small steps. This is an obstruction to the
old completed-graph matching argument, not to StatementA on its
physical collar. -/
theorem theorem_a_ii_no_quadratic_pairing_on_completed_transition {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    let J := canonicalDatum ρ
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B_pair > (0:ℝ), ∃ B_enh > (0:ℝ),
      ∃ ℓ_enh > (0:ℝ), ∃ ℓ > (0:ℝ), ∃ cap > (0:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d > (0:ℝ),
      ∃ completion : TransitionCompletion U, ∃ x : Wing→ℝ,
      let U' := bridgeAdmissionGeometry U cap
      U'.valid ∧ critical J U' φ ∧ U'.stageRegion=ball 0 d ∧
      U'.graphRegion=ball 0 (d/2) ∧
      (∀ w, 2*U.δ < |x w| ∧ completion.χ w (x w,0)=1/2) ∧
      ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection),
        flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
        (∀ w, f.m w=(fun x L => φ x+r^2*Sf w (x,L))) ∧
        ∀ θ : F.Param,
          ∃ (S : Ioc (0:ℝ) H → Wing→Plane→ℝ)
            (e : Ioc (0:ℝ) H → Wing→Plane≃ₜ Plane)
            (a : Ioc (0:ℝ) H → Wing→ℝ→ℝ)
            (N : Ioc (0:ℝ) H → Wing→ℝ→ℕ),
            (∀ h : Ioc (0:ℝ) H,
              let T := F.atParam θ
              let m := gluedSelection T J φ U d r (h:ℝ) (S h) (a h) (N h)
              mapOK U' φ J T r (h:ℝ) m ∧
              (∀ w, TransitionCollar T J φ U w d r (h:ℝ) ℓ completion (S h w) (e h w)) ∧
              (∀ w z, |S h w z-Sf w z|≤B_pair*(h:ℝ))) ∧
            ∀ w D₀, 0≤D₀ → ∀ ε, 0<ε →
              ∃ h : Ioc (0:ℝ) H, (h:ℝ)≤ε ∧
                ∃ u : ℝ, |u-x w|<ε ∧ 2*U.δ < |u| ∧
                  0<completion.χ w (u,0) ∧ completion.χ w (u,0)<1 ∧
                  D₀*(h:ℝ)^2 < |S h w (u,0)-Sf w (u,0)| := by
  classical
  let J := canonicalDatum ρ
  obtain ⟨R,Rp,H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,
    B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,U,φ,d,dp,P,P1,completion,x,valid,valid',region,graph,lo,hi,
    crit,hl,curve,dom,win,point,select⟩ := theorem_a_ii_actual_cutoff_quadratic_obstruction hΩ F
  let cap := P+max B D
  have capPos : 0<cap := by dsimp [cap]; linarith only [P1,D1,le_max_right B D]
  refine ⟨R,Rp,H,Hp,Bpair,Bpairp,Benh,Benhp,ℓenh,ℓenhp,ℓ,ℓp,cap,capPos,U,φ,d,dp,completion,x,
    valid',crit,region,graph,fun w => ⟨(point w).1,(point w).2.2.2.1⟩,?_⟩
  intro r hr
  obtain ⟨Sf,f,hflow,henh,data,ref,lower,maps,roots⟩ := select r hr
  refine ⟨Sf,f,hflow,henh,fun w => (data w).2,?_⟩
  intro θ
  obtain ⟨Hθ,Hθp,HθH,chooseMap⟩ := maps θ
  choose S e a N y cert using fun h : Ioc (0:ℝ) H => chooseMap h.val h.property
  refine ⟨S,e,a,N,?_,?_⟩
  · intro h
    refine ⟨(cert h).1,?_,(cert h).2.2.1⟩
    intro w
    obtain ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,actual,first,_⟩ := (cert h).2.2.2 w
    exact ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,actual,first⟩
  intro w D₀ D0 ε ep
  let β := canonicalTransitionCoeff w completion.κ (x w)/4
  have bp : 0<β := div_pos (point w).2.2.2.2 (by norm_num)
  have nearAbs : ∀ᶠ u : ℝ in 𝓝 (x w), 2*U.δ < |u| :=
    continuousAt_const.eventually_lt continuous_abs.continuousAt (point w).1
  have cc : Continuous (fun u : ℝ => completion.χ w (u,0)) :=
    (completion.cut w).smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have loχ : ∀ᶠ u in 𝓝 (x w), 0<completion.χ w (u,0) :=
    continuousAt_const.eventually_lt cc.continuousAt (by rw [(point w).2.2.2.1]; norm_num)
  have hiχ : ∀ᶠ u in 𝓝 (x w), completion.χ w (u,0)<1 :=
    cc.continuousAt.eventually_lt continuousAt_const (by rw [(point w).2.2.2.1]; norm_num)
  obtain ⟨η,ηp,near⟩ := Metric.mem_nhds_iff.mp (nearAbs.and (loχ.and hiχ))
  let ε₀ := min ε η
  have ε0p : 0<ε₀ := lt_min ep ηp
  let budget := globalQuadraticResidualBudget D₀ B completion.firstCost completion.κ (r^2)
  have budget0 : 0≤budget := by
    have := completion.firstCost_one
    have := completion.κ_pos
    unfold budget globalQuadraticResidualBudget
    positivity
  let move := completion.firstCost*r^2+1
  have movep : 0<move := by
    have := completion.firstCost_one
    dsimp [move]; positivity
  let t := min (1/2:ℝ) (min (Hθ/2) (min (ε₀/2) (min (β/(2*(budget+1))) (ε₀/(2*move)))))
  have tp : 0<t := lt_min (by norm_num) (lt_min (half_pos Hθp) (lt_min (half_pos ε0p)
    (lt_min (div_pos bp (by positivity)) (div_pos ε0p (by positivity)))))
  have faces : t≤1/2 ∧ t≤Hθ/2 ∧ t≤ε₀/2 ∧ t≤β/(2*(budget+1)) ∧ t≤ε₀/(2*move) := by
    have b : t≤t := le_rfl
    simpa only [t,le_min_iff] using b
  obtain ⟨t1,tH,tε,tb,tm⟩ := faces
  have tOne : t≤1 := t1.trans (by norm_num)
  have t2 : t^2≤t := by nlinarith only [mul_le_mul_of_nonneg_right tOne tp.le]
  have t3 : t^3≤t := by
    nlinarith only [mul_le_mul_of_nonneg_right t2 tp.le,t2]
  have hsmall : t^3≤Hθ := (t3.trans tH).trans (half_le_self Hθp.le)
  let h : Ioc (0:ℝ) H := ⟨t^3,pow_pos tp _,hsmall.trans HθH⟩
  have st : budget*t<β := by
    have bd := (le_div_iff₀ (show 0<2*(budget+1) by positivity)).mp tb
    nlinarith only [bd,bp,tp]
  have radius : transitionComparisonRadius completion.firstCost (r^2) t<ε₀ := by
    have fc := zero_le_one.trans completion.firstCost_one
    calc _ = completion.firstCost*r^2*t^3+t^2 := by unfold transitionComparisonRadius; ring
      _ ≤ completion.firstCost*r^2*t+t :=
        add_le_add (mul_le_mul_of_nonneg_left t3 (by positivity)) t2
      _ = move*t := by dsimp [move]; ring
      _ ≤ ε₀/2 := by
        have z := (le_div_iff₀ (show 0<2*move by positivity)).mp tm
        nlinarith only [z]
      _ < _ := half_lt_self ε0p
  obtain ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,Dchart,actual,first,eq,cond⟩ := (cert h).2.2.2 w
  obtain ⟨u,hu,violate⟩ := (cond hsmall).2.2 D₀ D0 t ⟨tp,tOne⟩ rfl st
  have close : |u-x w|<ε₀ := hu.trans_lt radius
  have mem : u∈ball (x w) η := by
    rw [mem_ball,Real.dist_eq]
    exact close.trans_le (min_le_right ..)
  obtain ⟨outer,lc,hc⟩ := near mem
  exact ⟨h,(t3.trans tε).trans ((half_le_self ε0p.le).trans (min_le_left ..)),u,
    close.trans_le (min_le_left ..),outer,lc,hc,violate⟩

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
