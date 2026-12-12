module
public import RKPilot.GeneralTableau.MatchedCommonFiniteChordCalculus
import all RKPilot.GeneralTableau.BridgePhysicalHessian
import all RKPilot.GeneralTableau.StageSecondVariation
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! R28. Mixed variations on the original physical RK stage ball.
The first argument of the Hessian can move both physical state
and detuning, whose actual input parameter is lambda = nu*L.
The slow first columns and the sign of the fast fibre column
will also be used for the genuine finite multiplier. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

def chordPhysicalField (ρ : Radii) (y : Plane×Plane) : Plane :=
  vector (canonicalDatum ρ) y.2.1 y.2.2 y.1

theorem chord_physical_field_regular (ρ : Radii) : ContDiff ℝ ω (chordPhysicalField ρ) := by
  have eq : chordPhysicalField ρ=(fun y : Plane×Plane=>(y.1.1^2-y.1.2,y.2.1*(y.1.1-y.2.2))) := by
    funext y; exact canonical_vector _ _ _
  rw [eq]; fun_prop

theorem chord_physical_joint_jets {ρ : Radii} (d W : ℝ) :
    ∃ K≥(1:ℝ), ∀ ν∈Icc (0:ℝ) 1, ∀ L, |L|≤W → ∀ p : Plane, ‖p‖≤d →
      FiniteJetBound 2 K (chordPhysicalField ρ) (p,(ν,ν*L)) := by
  let B := closedBall (0:Plane) d ×ˢ (Icc (0:ℝ) 1×ˢ Icc (-W) W)
  have c : IsCompact B := isCompact_closedBall .. |>.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K,K1,j⟩ := compact_finite_jet_bound c (fun _ _ => (chord_physical_field_regular ρ).contDiffAt.of_le (by simp)) 2
  refine ⟨K,K1,fun ν hn L hl p hp=>j _ ?_⟩
  have lam : |ν*L|≤W := by
    rw [abs_mul,abs_of_nonneg hn.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn.2).trans hl
  exact ⟨by simpa using hp,hn,abs_le.mp lam⟩

theorem chord_field_state_column {ρ : Radii} (ν lam : ℝ) (p v : Plane) :
    fderiv ℝ (chordPhysicalField ρ) (p,(ν,lam)) (v,0)=(2*p.1*v.1-v.2,ν*v.1) := by
  have d := ((chord_physical_field_regular ρ).differentiable (by decide) (p,(ν,lam))).hasFDerivAt.comp
    (f:=fun x : Plane=>(x,(ν,lam))) p
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (ν,lam) p))
  have c := congrArg (fun A : Plane→L[ℝ] Plane=>A v) d.fderiv
  change fderiv ℝ (vector (canonicalDatum ρ) ν lam) p v=fderiv ℝ (chordPhysicalField ρ) (p,(ν,lam)) (v,0) at c
  exact c.symm.trans (canonical_vector_derivative ν lam p v)

/-- The natural physical norm of a direction in the actual (p,L)
chart: the physical parameter direction is nu times the L direction. -/
def chordDirectionWeight (ν : ℝ) (v : Plane×ℝ) : ℝ := max ‖v.1‖ |ν*v.2|

structure ActualFiniteChordJets {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (d r h C : ℝ) : Prop where
  regular : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d (r^2) h) (p,L)
  hessian : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    ∀ a b : Plane×ℝ,
      ‖secondVariation (cell T (canonicalDatum ρ) w d (r^2) h) (p,L) a b‖≤
        C*h*chordDirectionWeight (r^2) a*chordDirectionWeight (r^2) b
  columns : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
    let A := fderiv ℝ (cell T (canonicalDatum ρ) w d (r^2) h) (p,L)
    |(A ((0,1),0)).1-h|≤C*h^2 ∧
    |(A ((0,1),0)).2-1|≤C*h^2*r^2 ∧
    |(A ((1,0),0)).2|≤C*h*r^2

set_option maxHeartbeats 4500000 in
/-- Uniform weighted Hessian and leading physical fibre columns of
the literal simultaneous-stage selector, on the full convex
physical half ball, not just on either chosen graph. -/
theorem uniform_actual_finite_chord_jets {ρ : Radii} (F : Family) (U : Uniform)
    {d : ℝ} (dp : 0<d) :
    ∃ H>0, ∃ C>0, H≤1 ∧
      ∀ r∈Ioc 0 (1:ℝ), ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        ActualFiniteChordJets (ρ:=ρ) (F.atParam θ) U d r h C := by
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
  let C := 8*B*K+2*B^2*K*(2*d+1)+2*B^2*K+2*B
  have Cp : 0<C := by unfold C; positivity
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
  have all (w : Wing) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (p : Plane) (p0 : ‖p‖≤d/2) :
      ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d ν h) (p,L) ∧
      (∀ a b : Plane×ℝ, ‖secondVariation (cell T (canonicalDatum ρ) w d ν h) (p,L) a b‖≤
        C*h*chordDirectionWeight ν a*chordDirectionWeight ν b) ∧
      let A := fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) (p,L)
      |(A ((0,1),0)).1-h|≤C*h^2 ∧ |(A ((0,1),0)).2-1|≤C*h^2*ν ∧ |(A ((1,0),0)).2|≤C*h*ν := by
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
    refine ⟨actual ▸ (orientation w).contDiff.contDiffAt.comp z ore,?_,?_⟩
    · intro a b
      rw [actual,SecondVariation.linear_comp (orientation w) ore,orientation_norm]
      have e := (est _ (wt w) a b).2.1
      change ‖secondVariation out z a b‖≤_ at e
      rw [tabs] at e
      have cb : 8*B*K≤C := by
        unfold C
        have a : 0≤2*B^2*K*(2*d+1) := by positivity
        have b : 0≤2*B^2*K := by positivity
        linarith only [a,b,B0]
      apply e.trans
      rw [show 8*h*B*K*chordDirectionWeight ν a*chordDirectionWeight ν b =
        (8*B*K)*h*chordDirectionWeight ν a*chordDirectionWeight ν b by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cb hp.le) (by unfold chordDirectionWeight; positivity))
        (by unfold chordDirectionWeight; positivity)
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
    have vy (j) : |(kv j).2-1|≤2*h*B*K := (norm_snd_le (kv j-(0,1))).trans (ev j)
    have xj (j) : |(stages z j).1|≤d := (norm_fst_le _).trans (sb j)
    have fastErr (j) :
        |2*(stages z j).1*(kv j).1-(kv j).2+1|≤(2*d+1)*(2*h*B*K) := by
      rw [show 2*(stages z j).1*(kv j).1-(kv j).2+1=
        2*(stages z j).1*(kv j).1-((kv j).2-1) by ring]
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      have e := mul_le_mul (mul_le_mul_of_nonneg_left (xj j) (by norm_num : 0≤(2:ℝ)))
        (vx j) (abs_nonneg _) (by positivity : 0≤2*d)
      nlinarith only [e,vy j]
    have weighted (g : Fin (F.stages θ.1)→ℝ) {A : ℝ} (A0 : 0≤A) (bd : ∀ j, |g j|≤A) :
        |∑ j,bv j*g j|≤B*A := by
      have e := weighted_sum bv (fun j=>(g j,0):Fin (F.stages θ.1)→Plane) (wt w) A0
        (fun j=>by simpa [Prod.norm_def,Real.norm_eq_abs] using bd j)
      have b := (norm_fst_le _).trans e
      simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,Real.norm_eq_abs] using b
    have fast : |∑ j,bv j*(2*(stages z j).1*(kv j).1-(kv j).2+1)|≤B*((2*d+1)*(2*h*B*K)) :=
      weighted _ (by positivity) fastErr
    have slowV : |∑ j,bv j*(ν*(kv j).1)|≤B*(ν*(2*h*B*K)) :=
      weighted _ (by positivity) (fun j=>by rw [abs_mul,abs_of_nonneg ν1.1]; exact mul_le_mul_of_nonneg_left (vx j) ν1.1)
    have slowH : |∑ j,bv j*(ν*(kh j).1)|≤B*(ν*2) :=
      weighted _ (by positivity) (fun j=>by
        rw [abs_mul,abs_of_nonneg ν1.1]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (eh j)) ν1.1)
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
    change |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).1-h|≤C*h^2 ∧
      |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uv).2-1|≤C*h^2*ν ∧
      |(fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) z Uh).2|≤C*h*ν
    rw [af,av,ah]
    simp only [abs_mul,abs_neg,abs_of_pos hp,tabs]
    refine ⟨(mul_le_mul_of_nonneg_left fast hp.le).trans ?_,
      (mul_le_mul_of_nonneg_left slowV hp.le).trans ?_,(mul_le_mul_of_nonneg_left slowH hp.le).trans ?_⟩ <;>
      unfold C <;> nlinarith only [show 0≤8*B*K*h^2 by positivity,
        show 0≤2*B^2*K*h^2 by positivity,show 0≤2*B*h^2 by positivity,
        show 0≤2*B^2*K*(2*d+1)*h^2 by positivity,
        show 0≤8*B*K*h^2*ν by positivity,show 0≤2*B^2*K*(2*d+1)*h^2*ν by positivity,
        show 0≤2*B*h^2*ν by positivity,show 0≤8*B*K*h*ν by positivity,
        show 0≤2*B^2*K*(2*d+1)*h*ν by positivity,show 0≤2*B^2*K*h*ν by positivity]
  exact ⟨fun w L hl p hp=>(all w L hl p hp).1,fun w L hl p hp=>(all w L hl p hp).2.1,
    fun w L hl p hp=>(all w L hl p hp).2.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
