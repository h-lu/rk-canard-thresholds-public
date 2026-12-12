module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHermiteTransport
import all RKPilot.GeneralTableau.MatchedCommonPhysicalChordJets
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.StageSecondVariation
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.BridgePhysicalHessian
import all RKPilot.GeneralTableau.BaseStage

/-! R30. Sharp physical stage and column weights on the original
near-parabolic strip. The fast Euler error and the error in the fast
fibre column contain the physical abscissa (plus nu). A bare O(h²)
column error does not suffice when h and r are independent. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem sharp_scalar_weight {n : ℕ} {b v : Fin n→ℝ} {B A : ℝ}
    (wt : ∑ j,|b j|≤B) (A0 : 0≤A) (bound : ∀ j, |v j|≤A) :
    |∑ j,b j*v j|≤B*A := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _≤∑ j,|b j| *A := Finset.sum_le_sum fun j _=>by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound j) (abs_nonneg _)
    _≤_ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wt A0

/-- Certified on the physical half-ball in the canonical strip,
not only at a reference trajectory. The parameter of the actual
field remains lambda = r² L, and the columns are taken in the
original physical chart. -/
structure ActualSharpFoldCells {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (d r h C : ℝ) : Prop where
  sharp : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    |p.1^2-p.2|≤40*r^2 →
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let A := fderiv ℝ F (p,L)
    |(A ((1,0),0)).1-1|≤C*h*(|p.1|+r^2) ∧
    |(A ((0,1),0)).1-h|≤C*h^2*(|p.1|+r^2) ∧
    |(A ((0,1),0)).2-1|≤C*h^2*r^2 ∧
    |(A ((1,0),0)).2|≤C*h*r^2 ∧
    |p.1-(F (p,L)).1-h*(p.1^2-p.2)|≤C*h^2*r^2*(|p.1|+r^2)

set_option maxHeartbeats 5000000 in
theorem uniform_actual_sharp_fold_cells {ρ : Radii} (F : Family) (U : Uniform)
    {d : ℝ} (dp : 0<d) :
    ∃ H>0, ∃ C>0, H≤1 ∧
      ∀ r∈Ioc 0 (1:ℝ), ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        ActualSharpFoldCells (ρ:=ρ) (F.atParam θ) U d r h C := by
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  obtain ⟨Kp,Kp1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨Kj,Kj1,jointJet⟩ := chord_physical_joint_jets (ρ:=ρ) d W
  let K := max Kp Kj
  have K1 : 1≤K := Kp1.trans (le_max_left ..)
  have K0 := zero_le_one.trans K1
  obtain ⟨B,B1,tables⟩ := family_cubic_bounds F
  have B0 := zero_le_one.trans B1
  let H := min 1 (min (1/(2*B*K)) (d/(4*B*K)))
  let Dspeed := 40+d+W
  let Dt := 2*B*Dspeed
  let Dx := 1+Dt
  let Cv := 4*Dx*B*K+2*B^2*K
  let Ch := 4*Dx+2*B
  let Ce := Dt*(Dx+1)+B*(Dx+W)
  let C := B*(Cv+Ch+2*B*K+2+Ce)+1
  have Cp : 0<C := by unfold C Cv Ch Ce Dx Dt Dspeed; positivity
  have Hp : 0<H := by unfold H; positivity
  refine ⟨H,Hp,C,Cp,min_le_left ..,?_⟩
  intro r hr h hh θ
  let T := F.atParam θ
  let ν := r^2
  have ν1 : ν∈Icc (0:ℝ) 1 := ⟨sq_nonneg r,pow_le_one₀ hr.1.le hr.2⟩
  have hp := hh.1
  have small : h*B*K≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_left ..) : H≤1/(2*B*K)))
    linarith only [e]
  have stay : h*B*K≤d/4 := by
    have e := (le_div_iff₀ (show 0<4*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_right ..) : H≤d/(4*B*K)))
    linarith only [e]
  obtain ⟨o₀,row₀,wt₀,o₁,row₁,_,_,_,_,_⟩ := tables θ
  have row (w : Wing) : A06.RowBound (oriented T w).1 B := by cases w <;> first | exact row₀ | exact row₁
  have wt (w : Wing) : ∑ i, |(oriented T w).2.1 i|≤B := by cases w <;> exact wt₀
  have ord (w : Wing) : orderTwo (oriented T w) := by cases w <;> first | exact o₀ | exact o₁
  have width (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) : |l|<W := by
    apply abs_lt.mpr; constructor <;> dsimp [W] <;>
      linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  let V := fun l=>vector (canonicalDatum ρ) ν (ν*l)
  have bd (l : ℝ) (hl : |l|≤W) (p : Plane) (hp : ‖p‖≤d) : ‖V l p‖≤K :=
    ((phys ν ν1 l hl p hp).value).trans (le_max_left ..)
  have lip (l : ℝ) (hl : |l|≤W) (p q : Plane) (hp : ‖p‖≤d) (hq : ‖q‖≤d) : ‖V l p-V l q‖≤K*‖p-q‖ :=
    (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(phys ν ν1 l hl x (by simpa using hx)).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact ((phys ν ν1 l hl x (by simpa using hx)).bound 1 (by decide)).trans (le_max_left ..))
      (show q∈closedBall 0 d by simpa using hq) (show p∈closedBall 0 d by simpa using hp)
  refine ⟨?_⟩
  intro w L hl p p0 gap
  dsimp only
  let q := (orientation w).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  let z := (p,L)
  let P := (0 : (Plane×ℝ)→L[ℝ] ℝ).prod (ν • ContinuousLinearMap.snd ℝ Plane ℝ)
  let par := fun t : Plane×ℝ=>((ν,ν*t.2):Plane)
  have aff : par=fun t=>((ν,0):Plane)+P t := by funext t; ext <;> simp [par,P]
  let f := chordPhysicalField ρ
  let tau := w.sign*h
  let G := fun y : (Plane×ℝ)×Plane=>f (y.2,par y.1)
  let stages := fun t : Plane×ℝ=>boxStages (oriented T w) (fun y=>G (t,y)) d tau (q t)
  let Wj := fun j (t : Plane×ℝ)=>(stages t j,par t)
  let rate := fun j t=>f (Wj j t)
  let out := fun t=>q t+tau • ∑ j,(oriented T w).2.1 j • rate j t
  have tabs : |tau|=h := by cases w <;> simp [tau,Wing.sign,abs_of_nonneg hp.le]
  have qs : ‖q z‖≤d/2 := (orientation_norm w p).trans_le p0
  obtain ⟨path⟩ := stage_path (oriented T w) (V L) dp hp.le B1 K1 (row w) small stay
    (bd L (width L hl).le) (lip L (width L hl).le) (q z) qs
  have ds := path.inside tau tabs.le
  have rs0 : Stages (oriented T w).1 (fun y=>G (z,y)) tau (q z) (path.stages tau) := path.rows _ tabs.le
  have slice : ∀ᶠ t : Plane×ℝ in 𝓝 z, ∀ y u, ‖y‖≤d → ‖u‖≤d →
      ‖G (t,y)-G (t,u)‖≤K*‖y-u‖ := by
    have e := (show Continuous (fun t : Plane×ℝ=>|t.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const (show |z.2|<W from width L hl)
    filter_upwards [e] with t ht y u hy hu
    exact lip t.2 ht.le y u hy hu
  have preg : ContDiff ℝ ω par := aff ▸ contDiff_const.add P.contDiff
  have freg : ContDiff ℝ ω f := chord_physical_field_regular ρ
  have greg : ContDiff ℝ ω G := freg.comp (contDiff_snd.prodMk (preg.comp contDiff_fst))
  obtain ⟨sr,rows⟩ := parameter_stage_germ (q:=q) (V:=G) ds rs0 q.contDiff.contDiffAt
    (fun _=>greg.contDiffAt) K0 (row w) (by rw [tabs]; exact small) slice
  have sel : stages z=path.stages tau := boxStages_path path tabs.le
  have sb (j) : ‖stages z j‖≤d := (norm_le_pi_norm _ j).trans (sel ▸ ds.le)
  have stageJet (j) := jointJet ν ν1 L (width L hl).le (stages z j) (sb j)
  have fr (j) : ContDiffAt ℝ 2 f (Wj j z) := freg.contDiffAt.of_le (by decide)
  have first (j) : ‖fderiv ℝ f (Wj j z)‖≤K := by
    rw [←norm_iteratedFDeriv_one]
    exact ((stageJet j).bound 1 (by decide)).trans (le_max_right ..)
  have second (j) (a b : Plane×Plane) : ‖secondVariation f (Wj j z) a b‖≤K*‖a‖*‖b‖ :=
    SecondVariation.norm_bound (((stageJet j).bound 2 le_rfl).trans (le_max_right ..)) a b
  have sr2 (j) : ContDiffAt ℝ 2 (fun t=>stages t j) z := (contDiffAt_pi.mp sr j).of_le (by decide)
  have rr (j) : ContDiffAt ℝ 2 (rate j) z := (fr j).comp z ((sr2 j).prodMk (preg.contDiffAt.of_le (by decide)))
  have pp : ContDiffAt ℝ 2 par z := preg.contDiffAt.of_le (by decide)
  have pD : fderiv ℝ par z=P := aff ▸ (P.hasFDerivAt.const_add (ν,0)).fderiv
  have sz (v : Plane×ℝ) : ‖(fderiv ℝ q z v,fderiv ℝ par z v)‖≤chordDirectionWeight ν v := by
    rw [q.fderiv,pD]
    apply norm_prod_le_iff.mpr
    refine ⟨(orientation_norm w v.1).trans_le (le_max_left ..),?_⟩
    change max |(0:ℝ)| |ν*v.2|≤_
    rw [abs_zero,max_eq_right (abs_nonneg _)]
    exact le_max_right .. 
  have rowlaw : ∀ᶠ t in 𝓝 z, ∀ j, stages t j=q t+tau • ∑ k,(oriented T w).1 j k • rate k t := rows
  have est (weights : Fin (F.stages θ.1)→ℝ) (wb : ∑ j, |weights j|≤B) (a b : Plane×ℝ) :=
    SecondVariation.stage_output (T:=((oriented T w).1,weights,(oriented T w).2.2))
      (s:=fun j t=>stages t j) q.contDiff.contDiffAt pp sr2 fr rowlaw (row w) wb B0 K0 K0
      (by rw [tabs]; exact small) first second (sz a) (sz b) (SecondVariation.linear q z a b)
      (aff ▸ SecondVariation.affine P (ν,0) z a b)
  have ore : ContDiffAt ℝ 2 out z := q.contDiff.contDiffAt.add
    ((ContDiffAt.sum fun j _=>(rr j).const_smul ((oriented T w).2.1 j)).const_smul tau)
  have actual : cell T (canonicalDatum ρ) w d ν h=(fun t=>orientation w (out t)) := rfl
  let Uv := (((0,1),0):Plane×ℝ)
  let Uh := (((1,0),0):Plane×ℝ)
  have stageVar (j) (v : Plane×ℝ) :
      ‖fderiv ℝ (fun t=>stages t j) z v-q v‖≤2*h*B*K*chordDirectionWeight ν v := by
    have e := (est ((oriented T w).1 j) (row w j) v v).2.2.1
    have eq : (fun t=>stages t j)=ᶠ[𝓝 z] fun t=>q t+tau • ∑ k,(oriented T w).1 j k • rate k t :=
      rowlaw.mono fun t ht=>ht j
    change ‖fderiv ℝ _ z v-fderiv ℝ q z v‖≤_ at e
    rw [←eq.fderiv_eq,q.fderiv,tabs] at e
    exact e
  let kv := fun j=>fderiv ℝ (fun t=>stages t j) z Uv
  let kh := fun j=>fderiv ℝ (fun t=>stages t j) z Uh
  have vnorm : chordDirectionWeight ν Uv=1 := by norm_num [chordDirectionWeight,Uv,Prod.norm_def]
  have hnorm : chordDirectionWeight ν Uh=1 := by norm_num [chordDirectionWeight,Uh,Prod.norm_def]
  have qv : q Uv=(0,1) := by cases w <;> simp [q,Uv,orientation,outward]
  have qh : q Uh=orientation w (1,0) := rfl
  have ev (j) : ‖kv j-((0,1):Plane)‖≤2*h*B*K := by
    have b := stageVar j Uv
    rw [vnorm,mul_one,qv] at b
    exact b
  have eh (j) : ‖kh j‖≤2 := by
    have b := stageVar j Uh
    rw [hnorm,mul_one] at b
    have n : ‖q Uh‖=1 := by rw [qh,orientation_norm]; norm_num [Prod.norm_def]
    linarith only [norm_le_norm_sub_add (kh j) (q Uh),b,n,small]
  have dRate (j) (v : Plane) :
      fderiv ℝ (rate j) z (v,0)=
        (2*(stages z j).1*(fderiv ℝ (fun t=>stages t j) z (v,0)).1-
          (fderiv ℝ (fun t=>stages t j) z (v,0)).2,
          ν*(fderiv ℝ (fun t=>stages t j) z (v,0)).1) := by
    have dr := ((fr j).differentiableAt (by decide)).hasFDerivAt.comp z
      (((sr2 j).differentiableAt (by decide)).hasFDerivAt.prodMk (pp.differentiableAt (by decide)).hasFDerivAt)
    rw [show fderiv ℝ (rate j) z=_ from dr.fderiv,pD]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,show P (v,0)=0 by simp [P]]
    change fderiv ℝ f (Wj j z) (fderiv ℝ (fun t=>stages t j) z (v,0),0)=_
    exact chord_field_state_column ν (ν*L) (stages z j) _
  have outD (v : Plane×ℝ) :
      fderiv ℝ out z v=q v+tau • ∑ j,(oriented T w).2.1 j • fderiv ℝ (rate j) z v := by
    rw [show fderiv ℝ out z=_ from (q.hasFDerivAt.fun_add
      ((HasFDerivAt.fun_sum (u:=Finset.univ) fun j _=>((rr j).differentiableAt (by decide)).hasFDerivAt.const_smul
        ((oriented T w).2.1 j)).const_smul tau)).fderiv]
    simp [sum_apply]
  have dActual (v : Plane×ℝ) :
      fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z v=
        orientation w (fderiv ℝ out z v) := by
    rw [actual,show fderiv ℝ (fun t=>orientation w (out t)) z=_ from
      ((orientation w).hasFDerivAt.comp z (ore.differentiableAt (by decide)).hasFDerivAt).fderiv]
    rfl
  have sx : |outward w|=1 := by cases w <;> norm_num [outward]
  have st : outward w*tau= -h := by cases w <;> simp [outward,tau,Wing.sign]
  let bv := fun j : Fin (F.stages θ.1)=>(oriented T w).2.1 j
  have bsum : ∑ j,bv j=1 := (ord w).2.1
  have vx (j) : |(kv j).1|≤2*h*B*K := by
    have e := (norm_fst_le (kv j-(0,1))).trans (ev j)
    simpa [Real.norm_eq_abs] using e

  have Dsp : 0<Dspeed := by unfold Dspeed; positivity
  have Dt0 : 0≤Dt := by unfold Dt; positivity
  have Dx0 : 0≤Dx := by unfold Dx; positivity
  have Cv0 : 0≤Cv := by unfold Cv; positivity
  have Ch0 : 0≤Ch := by unfold Ch; positivity
  have Ce0 : 0≤Ce := by unfold Ce; positivity
  have speed : ‖V L (q z)‖≤ν*Dspeed := by
    change ‖vector (canonicalDatum ρ) ν (ν*L) (orientation w p)‖≤_
    rw [canonical_vector,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    have ax : |(orientation w p).1|=|p.1| := by cases w <;> simp [orientation,outward]
    have sqx : (orientation w p).1^2=p.1^2 := by cases w <;> simp [orientation,outward]
    have sy : (orientation w p).2=p.2 := by cases w <;> rfl
    have px : |p.1|≤d/2 := (norm_fst_le p).trans p0
    refine ⟨?_,?_⟩
    · rw [sqx,sy]
      have b : 40≤Dspeed := by unfold Dspeed; linarith only [dp,Wp]
      exact gap.trans (by have a := mul_le_mul_of_nonneg_left b ν1.1; change 40*ν≤_ ; linarith only [a])
    · rw [abs_mul,abs_of_nonneg ν1.1]
      have e := abs_sub (orientation w p).1 (ν*L)
      rw [ax,abs_mul,abs_of_nonneg ν1.1] at e
      apply mul_le_mul_of_nonneg_left (e.trans ?_) ν1.1
      unfold Dspeed
      nlinarith only [px,width L hl,mul_le_of_le_one_left (abs_nonneg L) ν1.2,dp]
  have travel (j) : ‖stages z j-q z‖≤Dt*h*ν := by
    rw [sel]
    exact (path.travel tau tabs.le j).trans (by
      rw [tabs]
      exact (mul_le_mul_of_nonneg_left speed (by positivity : 0≤2*B*h)).trans_eq (by unfold Dt; ring))
  let Q := |p.1|+ν
  have Q0 : 0≤Q := by unfold Q; positivity
  have xbase : |(q z).1|=|p.1| := by cases w <;> simp [q,z,orientation,outward]
  have xj (j) : |(stages z j).1|≤Dx*Q := by
    have tr := (norm_fst_le (stages z j-q z)).trans (travel j)
    have a := abs_add_le ((stages z j).1-(q z).1) (q z).1
    rw [sub_add_cancel,xbase] at a
    change |(stages z j).1-(q z).1|≤Dt*h*ν at tr
    have h1 : h≤1 := hh.2.trans (min_le_left ..)
    have e := mul_le_mul_of_nonneg_right h1 (show 0≤Dt*ν by positivity)
    unfold Dx Q
    nlinarith only [a,tr,e,mul_nonneg Dt0 (abs_nonneg p.1),ν1.1]
  have rowDer (j) (v : Plane×ℝ) :
      fderiv ℝ (fun t=>stages t j) z v=
        q v+tau • ∑ k,(oriented T w).1 j k • fderiv ℝ (rate k) z v := by
    have eq : (fun t=>stages t j)=ᶠ[𝓝 z] fun t=>q t+tau • ∑ k,(oriented T w).1 j k • rate k t :=
      rowlaw.mono fun t ht=>ht j
    rw [eq.fderiv_eq,show fderiv ℝ (fun t=>q t+tau • ∑ k,(oriented T w).1 j k • rate k t) z=_ from
      (q.hasFDerivAt.fun_add
        ((HasFDerivAt.fun_sum (u:=Finset.univ) fun k _=>((rr k).differentiableAt (by decide)).hasFDerivAt.const_smul
          ((oriented T w).1 j k)).const_smul tau)).fderiv]
    simp [sum_apply]
  have vy (j) : |(kv j).2-1|≤2*h^2*B^2*K*ν := by
    have eq : (kv j).2-1=tau*(∑ k,(oriented T w).1 j k*(ν*(kv k).1)) := by
      have e := congrArg Prod.snd (rowDer j Uv)
      rw [qv] at e
      simp_rw [show ∀ k, fderiv ℝ (rate k) z Uv=(2*(stages z k).1*(kv k).1-(kv k).2,ν*(kv k).1) from fun k=>dRate k (0,1)] at e
      simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul] at e
      change (kv j).2=1+_ at e
      linarith only [e]
    rw [eq,abs_mul,tabs]
    have bd := sharp_scalar_weight (v:=fun k=>ν*(kv k).1) (row w j) (show 0≤ν*(2*h*B*K) by positivity)
      (fun k=>by rw [abs_mul,abs_of_nonneg ν1.1]; exact mul_le_mul_of_nonneg_left (vx k) ν1.1)
    exact (mul_le_mul_of_nonneg_left bd hp.le).trans_eq (by ring)
  have hy (j) : |(kh j).2|≤2*h*B*ν := by
    have eq : (kh j).2=tau*(∑ k,(oriented T w).1 j k*(ν*(kh k).1)) := by
      have e := congrArg Prod.snd (rowDer j Uh)
      rw [qh] at e
      simp_rw [show ∀ k, fderiv ℝ (rate k) z Uh=(2*(stages z k).1*(kh k).1-(kh k).2,ν*(kh k).1) from fun k=>dRate k (1,0)] at e
      simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul] at e
      change (kh j).2=0+_ at e
      simpa only [zero_add] using e
    rw [eq,abs_mul,tabs]
    have bd := sharp_scalar_weight (v:=fun k=>ν*(kh k).1) (row w j) (show 0≤ν*2 by positivity)
      (fun k=>by rw [abs_mul,abs_of_nonneg ν1.1]; exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (eh k)) ν1.1)
    exact (mul_le_mul_of_nonneg_left bd hp.le).trans_eq (by ring)
  have khx (j) : |(kh j).1|≤2 := (norm_fst_le _).trans (eh j)
  have h1 : h≤1 := hh.2.trans (min_le_left ..)
  have fastErr (j) : |2*(stages z j).1*(kv j).1-(kv j).2+1|≤Cv*h*Q := by
    rw [show 2*(stages z j).1*(kv j).1-(kv j).2+1=
      2*(stages z j).1*(kv j).1-((kv j).2-1) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have a := mul_le_mul (mul_le_mul_of_nonneg_left (xj j) (by norm_num : 0≤(2:ℝ)))
      (vx j) (abs_nonneg _) (by positivity : 0≤2*(Dx*Q))
    have b := mul_le_mul_of_nonneg_right h1 (show 0≤2*h*B^2*K*ν by positivity)
    have c := mul_le_mul_of_nonneg_left (show ν≤Q by unfold Q; linarith only [abs_nonneg p.1]) (show 0≤2*h*B^2*K by positivity)
    unfold Cv
    nlinarith only [a,b,c,vy j]
  have fastH (j) : |2*(stages z j).1*(kh j).1-(kh j).2|≤Ch*Q := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have a := mul_le_mul (mul_le_mul_of_nonneg_left (xj j) (by norm_num : 0≤(2:ℝ)))
      (khx j) (abs_nonneg _) (by positivity : 0≤2*(Dx*Q))
    have b := mul_le_mul_of_nonneg_right h1 (show 0≤2*B*ν by positivity)
    have c := mul_le_mul_of_nonneg_left (show ν≤Q by unfold Q; linarith only [abs_nonneg p.1]) (show 0≤2*B by positivity)
    unfold Ch
    nlinarith only [a,b,c,hy j]
  have yTravel (j) : |(stages z j).2-(q z).2|≤B*(Dx+W)*h*ν*Q := by
    have eq := congrArg Prod.snd (path.rows tau tabs.le j)
    change (path.stages tau j).2=((q z)+tau • ∑ k,(oriented T w).1 j k • V L (path.stages tau k)).2 at eq
    rw [←sel] at eq
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul] at eq
    have e : (stages z j).2-(q z).2=tau*∑ k,(oriented T w).1 j k*(V L (stages z k)).2 := by linarith only [eq]
    rw [e,abs_mul,tabs]
    have bound (k) : |(V L (stages z k)).2|≤ν*((Dx+W)*Q) := by
      change |(vector (canonicalDatum ρ) ν (ν*L) (stages z k)).2|≤_
      rw [canonical_vector,abs_mul,abs_of_nonneg ν1.1]
      have a := abs_sub (stages z k).1 (ν*L)
      rw [abs_mul,abs_of_nonneg ν1.1] at a
      apply mul_le_mul_of_nonneg_left (a.trans ?_) ν1.1
      have b := mul_le_mul_of_nonneg_left (width L hl).le ν1.1
      have c := mul_le_mul_of_nonneg_left (show ν≤Q by unfold Q; linarith only [abs_nonneg p.1]) Wp.le
      nlinarith only [xj k,b,c]
    exact (mul_le_mul_of_nonneg_left (sharp_scalar_weight (row w j) (by positivity) bound) hp.le).trans_eq (by ring)
  have rateErr (j) : |(V L (stages z j)).1-(V L (q z)).1|≤Ce*h*ν*Q := by
    change |(vector (canonicalDatum ρ) ν (ν*L) (stages z j)).1-
      (vector (canonicalDatum ρ) ν (ν*L) (q z)).1|≤_
    rw [canonical_vector,canonical_vector]
    dsimp only
    rw [show (stages z j).1^2-(stages z j).2-((q z).1^2-(q z).2)=
      ((stages z j).1-(q z).1)*((stages z j).1+(q z).1)-((stages z j).2-(q z).2) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have a : |(stages z j).1-(q z).1|≤Dt*h*ν := (norm_fst_le (stages z j-q z)).trans (travel j)
    have b : |(stages z j).1+(q z).1|≤(Dx+1)*Q := by
      refine (abs_add_le ..).trans ?_
      rw [xbase]
      unfold Q
      linarith only [xj j,ν1.1]
    have e := mul_le_mul a b (abs_nonneg _) (by positivity : 0≤Dt*h*ν)
    unfold Ce
    nlinarith only [e,yTravel j]
  have fH : |∑ j,bv j*(2*(stages z j).1*(kh j).1-(kh j).2)|≤B*(Ch*Q) :=
    sharp_scalar_weight (wt w) (by positivity) fastH
  have fast : |∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2+1)|≤B*(Cv*h*Q) :=
    sharp_scalar_weight (wt w) (by positivity) fastErr
  have slowV : |∑ j,bv j*(ν*(kv j).1)|≤B*(ν*(2*h*B*K)) :=
    sharp_scalar_weight (wt w) (by positivity) (fun j=>by rw [abs_mul,abs_of_nonneg ν1.1]; exact mul_le_mul_of_nonneg_left (vx j) ν1.1)
  have slowH : |∑ j,bv j*(ν*(kh j).1)|≤B*(ν*2) :=
    sharp_scalar_weight (wt w) (by positivity) (fun j=>by rw [abs_mul,abs_of_nonneg ν1.1]; exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (eh j)) ν1.1)
  have ax : (fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uh).1-1=
      -h*(∑ j,bv j*(2*(stages z j).1*(kh j).1-(kh j).2)) := by
    rw [dActual,outD,qh]
    change outward w*((orientation w (1,0))+tau • ∑ j,bv j • fderiv ℝ (rate j) z Uh).1-1=_
    simp_rw [show ∀ j, fderiv ℝ (rate j) z Uh=(2*(stages z j).1*(kh j).1-(kh j).2,ν*(kh j).1) from fun j=>dRate j (1,0)]
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul]
    have act : outward w*(orientation w (1,0)).1=1 := by cases w <;> simp [orientation,outward]
    rw [mul_add,act,←mul_assoc,st]
    ring
  have af : (fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).1-h=
      -h*(∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2+1)) := by
    rw [dActual,outD,qv]
    change outward w*(((0,1):Plane)+tau • ∑ j,bv j • fderiv ℝ (rate j) z Uv).1-h=_
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul,zero_add]
    simp_rw [show ∀ j, fderiv ℝ (rate j) z Uv=(2*(stages z j).1*(kv j).1-(kv j).2,ν*(kv j).1) from fun j=>dRate j (0,1)]
    change outward w*(tau*(∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2)))-h=_
    rw [show ∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2+1)=
      (∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2))+1 by simp_rw [mul_add,mul_one]; rw [Finset.sum_add_distrib,bsum]]
    rw [←mul_assoc,st]
    ring
  have av : (fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).2-1=tau*(∑ j,bv j*(ν*(kv j).1)) := by
    rw [dActual,outD,qv]
    change (((0,1):Plane)+tau • ∑ j,bv j • fderiv ℝ (rate j) z Uv).2-1=_
    simp_rw [show ∀ j, fderiv ℝ (rate j) z Uv=(2*(stages z j).1*(kv j).1-(kv j).2,ν*(kv j).1) from fun j=>dRate j (0,1)]
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,add_sub_cancel_left]
  have ah : (fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uh).2=tau*(∑ j,bv j*(ν*(kh j).1)) := by
    rw [dActual,outD,qh]
    change ((orientation w (1,0))+tau • ∑ j,bv j • fderiv ℝ (rate j) z Uh).2=_
    simp_rw [show ∀ j, fderiv ℝ (rate j) z Uh=(2*(stages z j).1*(kh j).1-(kh j).2,ν*(kh j).1) from fun j=>dRate j (1,0)]
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul]
    change 0+_=_ 
    rw [zero_add]

  have driftEq : p.1-(cell T (canonicalDatum ρ) w d ν h (p,L)).1-h*(p.1^2-p.2)=
      h*(∑ j,bv j*((V L (stages z j)).1-(V L (q z)).1)) := by
    rw [actual]
    change p.1-outward w*(out z).1-h*(p.1^2-p.2)=_
    unfold out
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul]
    have x : outward w*(q z).1=p.1 := by cases w <;> simp [q,z,orientation,outward]
    have rate0 : (V L (q z)).1=p.1^2-p.2 := by
      change (vector (canonicalDatum ρ) ν (ν*L) (orientation w p)).1=_
      rw [canonical_vector]
      cases w <;> simp [orientation,outward]
    rw [mul_add,x,←mul_assoc,st]
    change p.1-(p.1+(-h)*(∑ j,bv j*(V L (stages z j)).1))-h*(p.1^2-p.2)=_
    simp_rw [rate0,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,bsum,one_mul]
    ring
  have edrift := sharp_scalar_weight (wt w) (show 0≤Ce*h*ν*Q by positivity) rateErr
  change |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uh).1-1|≤C*h*Q ∧
    |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).1-h|≤C*h^2*Q ∧
    |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).2-1|≤C*h^2*ν ∧
    |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uh).2|≤C*h*ν ∧
    |p.1-(cell T (canonicalDatum ρ) w d ν h (p,L)).1-h*(p.1^2-p.2)|≤C*h^2*ν*Q
  rw [ax,af,av,ah,driftEq]
  simp only [abs_mul,abs_neg,abs_of_pos hp,tabs]
  have c1 : B*Ch≤C := by unfold C; nlinarith only [mul_nonneg B0 Cv0,mul_nonneg B0 Ce0,show 0≤2*B^2*K+2*B by positivity]
  have c2 : B*Cv≤C := by unfold C; nlinarith only [mul_nonneg B0 Ch0,mul_nonneg B0 Ce0,show 0≤2*B^2*K+2*B by positivity]
  have c3 : 2*B^2*K≤C := by unfold C; nlinarith only [mul_nonneg B0 Ch0,mul_nonneg B0 Cv0,mul_nonneg B0 Ce0,B0]
  have c4 : 2*B≤C := by unfold C; nlinarith only [mul_nonneg B0 Ch0,mul_nonneg B0 Cv0,mul_nonneg B0 Ce0,show 0≤2*B^2*K by positivity]
  have c5 : B*Ce≤C := by unfold C; nlinarith only [mul_nonneg B0 Ch0,mul_nonneg B0 Cv0,show 0≤2*B^2*K+2*B by positivity]
  refine ⟨(mul_le_mul_of_nonneg_left fH hp.le).trans ?_, (mul_le_mul_of_nonneg_left fast hp.le).trans ?_,
    (mul_le_mul_of_nonneg_left slowV hp.le).trans ?_,(mul_le_mul_of_nonneg_left slowH hp.le).trans ?_,
    (mul_le_mul_of_nonneg_left edrift hp.le).trans ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right c1 (show 0≤h*Q by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_right c2 (show 0≤h^2*Q by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_right c3 (show 0≤h^2*ν by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_right c4 (show 0≤h*ν by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_right c5 (show 0≤h^2*ν*Q by positivity)]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
