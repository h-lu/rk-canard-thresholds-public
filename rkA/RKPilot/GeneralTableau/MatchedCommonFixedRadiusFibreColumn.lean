module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusQuadratureRetained
import all RKPilot.GeneralTableau.MatchedCommonPhysicalChordJets
import all RKPilot.GeneralTableau.BridgePhysicalHessian
import all RKPilot.GeneralTableau.StageSecondVariation
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! R36. The next numerical multiplier interface: the canonical
physical field has a state-independent vertical column. Its second
variation on that fibre direction is zero, including the physical
detuning slot. Reading the simultaneous stage rows gives a genuine
additional h factor for the mixed fibre column, not a derivative of
the R28 pointwise flat-fibre inequality. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning FlowLimit
open scoped Topology ContDiff BigOperators
noncomputable section


/-- The canonical field's full physical mixed derivative vanishes
when its second direction is the vertical state direction,
even if its first direction contains the true affine parameters. -/
theorem canonical_chord_fibre_hessian_zero {ρ : Radii} (z a : Plane×Plane) :
    secondVariation (chordPhysicalField ρ) z a (((0,1),0):Plane×Plane)=0 := by
  let v := (((0,1),0):Plane×Plane)
  let f := chordPhysicalField ρ
  let ev := ContinuousLinearMap.apply ℝ Plane v
  have eq : (fun t=>fderiv ℝ f t v)=fun _=>(-1,0) := by
    funext t
    rcases t with ⟨p,ν,lam⟩
    rw [show fderiv ℝ f (p,ν,lam) v=(2*p.1*(0:ℝ)-1,ν*0) from chord_field_state_column ν lam p (0,1)]
    simp
  have reg := (chord_physical_field_regular ρ).contDiffAt (x:=z)
  have d := ev.hasFDerivAt.comp z (((reg.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  have e := d.fderiv
  change fderiv ℝ (fun t=>fderiv ℝ f t v) z=(ev.comp (fderiv ℝ (fderiv ℝ f) z)) at e
  rw [eq] at e
  rw [show fderiv ℝ (fun _ : Plane×Plane=>((-1,0):Plane)) z=0 from (hasFDerivAt_const ((-1,0):Plane) z).fderiv] at e
  have e' := congrArg (fun A : (Plane×Plane)→L[ℝ] Plane=>A a) e.symm
  rw [SecondVariation.apply_eq]
  exact e'

set_option maxHeartbeats 5000000 in
/-- Uniform mixed fibre Hessian on the literal selected RK physical
half-ball. The fixed vertical direction receives an additional h
from the simultaneous stages. The other direction keeps its actual
nu-weighted parameter norm. -/
theorem uniform_actual_physical_fibre_mixed_column {ρ : Radii} {n : ℕ} {T : Table n}
    (U : Uniform) {d B : ℝ} (dp : 0<d) (B1 : 1≤B)
    (rows₀ : A06.RowBound T.1 B) (rows₁ : A06.RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B) :
    ∃ H>0,∃ C>0,H≤1 ∧ ∀ r∈Ioc (0:ℝ) 1,∀ h∈Ioc 0 H,∀ (w : Wing) L,
      L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖≤d/2 →
      ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d (r^2) h) (p,L) ∧
      ∀ a : Plane×ℝ,‖secondVariation (cell T (canonicalDatum ρ) w d (r^2) h) (p,L) a ((0,1),0)‖≤
        C*h^2*chordDirectionWeight (r^2) a := by
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  obtain ⟨Kp,Kp1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨Kj,Kj1,jointJet⟩ := chord_physical_joint_jets (ρ:=ρ) d W
  let K := max Kp Kj
  have K1 : 1≤K := Kp1.trans (le_max_left ..)
  have K0 := zero_le_one.trans K1
  have B0 := zero_le_one.trans B1
  let H := min 1 (min (1/(2*B*K)) (d/(4*B*K)))
  let C := 12*B^2*K^2
  have Cp : 0<C := by unfold C; positivity
  have Hp : 0<H := by unfold H; positivity
  refine ⟨H,Hp,C,Cp,min_le_left ..,?_⟩
  intro r hr h hh w L hl p p0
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
  have row (w : Wing) : A06.RowBound (oriented T w).1 B := by cases w <;> assumption
  have wt (w : Wing) : ∑ i, |(oriented T w).2.1 i|≤B := by cases w <;> exact weights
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
  have est (weights : Fin n→ℝ) (wb : ∑ j, |weights j|≤B) (a b : Plane×ℝ) :=
    SecondVariation.stage_output (T:=((oriented T w).1,weights,(oriented T w).2.2))
      (s:=fun j t=>stages t j) q.contDiff.contDiffAt pp sr2 fr rowlaw (row w) wb B0 K0 K0
      (by rw [tabs]; exact small) first second (sz a) (sz b) (SecondVariation.linear q z a b)
      (aff ▸ SecondVariation.affine P (ν,0) z a b)

  have ore : ContDiffAt ℝ 2 out z := q.contDiff.contDiffAt.add
    ((ContDiffAt.sum fun j _=>(rr j).const_smul ((oriented T w).2.1 j)).const_smul tau)
  have actual : cell T (canonicalDatum ρ) w d ν h=(fun t=>orientation w (out t)) := rfl
  refine ⟨actual ▸ (orientation w).contDiff.contDiffAt.comp z ore,?_⟩
  intro a
  let v := (((0,1),0):Plane×ℝ)
  let W := chordDirectionWeight ν a
  let V := (((0,1),0):Plane×Plane)
  have vn : chordDirectionWeight ν v=1 := by norm_num [v,chordDirectionWeight,Prod.norm_def]
  have qv : q v=(0,1) := by cases w <;> simp [q,v,orientation,outward]
  have pv : P v=0 := by simp [P,v]
  have W0 : 0≤W := by unfold W chordDirectionWeight; positivity
  have stageVar (j) (b : Plane×ℝ) :
      ‖fderiv ℝ (fun t=>stages t j) z b-q b‖≤2*h*B*K*chordDirectionWeight ν b := by
    have e := (est ((oriented T w).1 j) (row w j) b b).2.2.1
    have eq : (fun t=>stages t j)=ᶠ[𝓝 z] fun t=>q t+tau • ∑ k,(oriented T w).1 j k • rate k t :=
      rowlaw.mono fun t ht=>ht j
    rw [←eq.fderiv_eq,q.fderiv,tabs] at e
    exact e
  have Wreg (j) : ContDiffAt ℝ 2 (Wj j) z := (sr2 j).prodMk pp
  have Wder (j) (b : Plane×ℝ) :
      fderiv ℝ (Wj j) z b=(fderiv ℝ (fun t=>stages t j) z b,P b) := by
    have d := ((sr2 j).differentiableAt (by decide)).hasFDerivAt.prodMk
      (pp.differentiableAt (by decide)).hasFDerivAt
    rw [show fderiv ℝ (Wj j) z=_ from d.fderiv,pD,ContinuousLinearMap.prod_apply]
  have firstA (j) : ‖fderiv ℝ (Wj j) z a‖≤2*W := by
    rw [Wder]
    apply norm_prod_le_iff.mpr
    have sa := stageVar j a
    have en := (norm_fst_le _).trans (sz a)
    have pn := (norm_snd_le _).trans (sz a)
    rw [q.fderiv] at en
    rw [pD] at pn
    exact ⟨by nlinarith only [norm_le_norm_sub_add (fderiv ℝ (fun t=>stages t j) z a) (q a),sa,en,
        mul_le_mul_of_nonneg_right small W0],by linarith only [pn,W0]⟩
  have firstV (j) : ‖fderiv ℝ (Wj j) z v-V‖≤2*h*B*K := by
    rw [Wder,pv,show V=((0,1),0) from rfl]
    have e := stageVar j v
    rw [vn,qv,mul_one] at e
    simpa [Prod.norm_def] using e
  have secondStage (j) : ‖secondVariation (fun t=>stages t j) z a v‖≤8*h*B*K*W := by
    have e := (est _ (wt w) a v).1
    rw [vn,tabs,mul_one] at e
    exact (norm_le_pi_norm _ j).trans e
  have coeff (j) : ‖secondVariation (rate j) z a v‖≤12*h*B*K^2*W := by
    rw [SecondVariation.comp (g:=Wj j) (fr j) (Wreg j)]
    have e := canonical_chord_fibre_hessian_zero (ρ:=ρ) (Wj j z) (fderiv ℝ (Wj j) z a)
    have cancel : secondVariation f (Wj j z) (fderiv ℝ (Wj j) z a) (fderiv ℝ (Wj j) z v)=
        secondVariation f (Wj j z) (fderiv ℝ (Wj j) z a) (fderiv ℝ (Wj j) z v-V) := by
      have ee : fderiv ℝ (fderiv ℝ f) (Wj j z) (fderiv ℝ (Wj j) z a) V=0 := by
        rw [←SecondVariation.apply_eq]
        exact e
      simp only [SecondVariation.apply_eq,map_sub,ee,sub_zero]
    rw [cancel]
    have r₂ : secondVariation (Wj j) z a v=(secondVariation (fun t=>stages t j) z a v,0) := by
      rw [show secondVariation (Wj j) z a v=_ from SecondVariation.prod (sr2 j) pp a v,
        show secondVariation par z a v=0 from aff ▸ SecondVariation.affine P (ν,0) z a v]
    rw [r₂]
    refine (norm_add_le ..).trans ?_
    have t1 : ‖fderiv ℝ f (Wj j z) (secondVariation (fun t=>stages t j) z a v,0)‖≤K*(8*h*B*K*W) := by
      refine ((fderiv ℝ f (Wj j z)).le_of_opNorm_le (first j) _).trans ?_
      rw [Prod.norm_def,show ‖(0:Plane)‖=0 from norm_zero,max_eq_left (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (secondStage j) K0
    have t2 := (second j (fderiv ℝ (Wj j) z a) (fderiv ℝ (Wj j) z v-V)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (firstA j) K0) (firstV j) (norm_nonneg _) (by positivity))
    nlinarith only [t1,t2]
  rw [actual,SecondVariation.linear_comp (orientation w) ore,orientation_norm]
  have rowEq : secondVariation out z a v= tau • ∑ j,(oriented T w).2.1 j • secondVariation (rate j) z a v := by
    rw [show secondVariation out z a v=_ from SecondVariation.row q.contDiff.contDiffAt rr tau (oriented T w).2.1 a v,
      SecondVariation.linear,zero_add]
  rw [rowEq,norm_smul,Real.norm_eq_abs,tabs]
  have outB := weighted_sum (oriented T w).2.1 (fun j=>secondVariation (rate j) z a v) (wt w)
    (show 0≤12*h*B*K^2*W by positivity) coeff
  exact (mul_le_mul_of_nonneg_left outB hp.le).trans_eq (by unfold C; ring)


theorem moving_physical_fibre_column {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {d r h C M L : ℝ} {p c : ℝ→Plane} {dp dc : Plane}
    (_hp : 0≤h) (C0 : 0≤C) (_M0 : 0≤M)
    (jets : ∀ l∈Icc U.Llo U.Lhi,∀ p : Plane,‖p‖≤d/2 →
      ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d (r^2) h) (p,l) ∧
      ∀ a,‖secondVariation (cell T (canonicalDatum ρ) w d (r^2) h) (p,l) a ((0,1),0)‖≤C*h^2*chordDirectionWeight (r^2) a)
    (hl : L∈Icc U.Llo U.Lhi) (pr : ‖p L‖≤d/2) (cr : ‖c L‖≤d/2)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, ‖p l‖≤d/2 ∧ ‖c l‖≤d/2)
    (pd : HasDerivWithinAt p dp (Icc U.Llo U.Lhi) L)
    (cd : HasDerivWithinAt c dc (Icc U.Llo U.Lhi) L)
    (pB : chordDirectionWeight (r^2) (dp,1)≤M) (cB : chordDirectionWeight (r^2) (dc,1)≤M)
    (proj : Plane→L[ℝ] ℝ) (projB : ∀ u, |proj u|≤‖u‖) :
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let Dv := ∫ s in (0:ℝ)..1, proj (secondVariation F (comparatorChord (p L) (c L) s,L)
      (finiteChord (dp,1) (dc,1) s) ((0,1),0))
    HasDerivWithinAt (fun l=>averagedPhysicalColumn F proj (p l) (c l) l (0,1)) Dv
      (Icc U.Llo U.Lhi) L ∧ |Dv|≤C*h^2*M := by
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let I := Icc U.Llo U.Lhi
  let D := physicalChordDomain U d
  let a := fun l=>(p l,l)
  let b := fun l=>(c l,l)
  let A := physicalColumnDifferential F proj (0,1)
  let G := fun z=>proj (fderiv ℝ F z ((0,1),0))
  have compact : IsCompact D := isCompact_closedBall .. |>.prod isCompact_Icc
  have conv : Convex ℝ D := (convex_closedBall ..).prod (convex_Icc ..)
  have reg (z : Plane×ℝ) (hz : z∈D) : ContDiffAt ℝ 2 F z :=
    (jets z.2 hz.2 z.1 (mem_closedBall_zero_iff.mp hz.1)).1
  have der (z : Plane×ℝ) (hz : z∈D) : HasFDerivWithinAt G (A z) D z :=
    (physical_column_differential (reg z hz) proj (0,1)).hasFDerivWithinAt
  have cont : ContinuousOn A D := physical_column_differential_continuous reg proj (0,1)
  have ha : a L∈D := ⟨mem_closedBall_zero_iff.mpr pr,hl⟩
  have hb : b L∈D := ⟨mem_closedBall_zero_iff.mpr cr,hl⟩
  have n : ∀ᶠ l in 𝓝[I] L,a l∈D ∧ b l∈D := by
    filter_upwards [near,self_mem_nhdsWithin] with l h hl
    exact ⟨⟨mem_closedBall_zero_iff.mpr h.1,hl⟩,⟨mem_closedBall_zero_iff.mpr h.2,hl⟩⟩
  have e := finite_chord_average_derivative compact conv der cont ha hb n
    (pd.prodMk (hasDerivAt_id' L).hasDerivWithinAt) (cd.prodMk (hasDerivAt_id' L).hasDerivWithinAt)
  have eq (l : ℝ) (s : ℝ) : finiteChord (a l) (b l) s=(comparatorChord (p l) (c l) s,l) := finiteChord_same_parameter .. 
  change HasDerivWithinAt (fun l=>∫ s in (0:ℝ)..1,proj (fderiv ℝ F (finiteChord (a l) (b l) s) ((0,1),0)))
    (∫ s in (0:ℝ)..1,physicalColumnDifferential F proj (0,1) (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)) I L at e
  simp_rw [eq,physical_column_differential_apply] at e
  refine ⟨e,?_⟩
  have cA : ContinuousOn (fun s=>A (finiteChord (a L) (b L) s)) (Icc 0 1) :=
    cont.comp (finiteChord_continuous _ _).continuousOn (fun s hs=>finiteChord_mem conv ha hb hs)
  have cint := cA.clm_apply (finiteChord_continuous ((dp,1):Plane×ℝ) (dc,1)).continuousOn
  have bound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      |A (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)|≤C*h^2*M := by
    have mem := finiteChord_mem conv ha hb hs
    rw [eq] at mem
    rw [show A (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)=_ from physical_column_differential_apply ..,eq]
    apply (projB _).trans
    have hess := (jets L hl _ (mem_closedBall_zero_iff.mp mem.1)).2 (finiteChord (dp,1) (dc,1) s)
    exact hess.trans (mul_le_mul_of_nonneg_left (chord_weight_convex pB cB hs) (mul_nonneg C0 (sq_nonneg h)))
  have B := chord_average_abs_bound cint bound
  change |∫ s in (0:ℝ)..1,physicalColumnDifferential F proj (0,1) (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)|≤_ at B
  simp_rw [physical_column_differential_apply,eq] at B
  exact B

/-- At an actual R35 cell the two vertical secant columns are
functions of the same moving numerical and inverse comparator
sources used in finiteShiftedFlowMultiplier. -/
def retainedPhysicalFibreColumn {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (p q : ℝ→Plane) (proj : Plane→L[ℝ] ℝ) (l : ℝ) : ℝ :=
  averagedPhysicalColumn (cell T (canonicalDatum ρ) w d (r^2) h) proj (p l)
    (shiftedFlowInput T f w r h (movingAlignedSource (ρ:=ρ) T U f w d r h q l,l)) l (0,1)

def fixedRadiusFibreVelocityBudget (U : Uniform) (r Kmesh Cl Kflow G : ℝ) : ℝ :=
  1+(1+comparatorSpatialBudget U)*(Kmesh*(U.δ/r)+(2*Kmesh+2*Cl)*(1+U.δ/r))+Kflow*r+G

set_option maxHeartbeats 3000000 in
/-- Discharge the extra h in the *actual* moving two-source vertical
columns. The source velocity uses the actual R35 full-chain gap,
rather than an independently assumed slope of a numerical graph. -/
theorem actual_retained_fixed_radius_fibre_columns {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh Kflow Cmult G C L : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G) (C0 : 0≤C)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (jets : ∀ l∈Icc U.Llo U.Lhi,∀ p : Plane,‖p‖≤d/2 →
      ContDiffAt ℝ 2 (cell T (canonicalDatum ρ) w d (r^2) h) (p,l) ∧
      ∀ a,‖secondVariation (cell T (canonicalDatum ρ) w d (r^2) h) (p,l) a ((0,1),0)‖≤C*h^2*chordDirectionWeight (r^2) a)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (gap : RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) G N)
    {k : ℕ} (hk : k<N) :
    ∀ proj : Plane→L[ℝ] ℝ, (∀ v,|proj v|≤‖v‖) →
      let I := Icc U.Llo U.Lhi
      let F := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h (p (k+1)) (p k) proj
      HasDerivWithinAt F (derivWithin F I L) I L ∧
        |derivWithin F I L|≤C*fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G*h^2*r^2 := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let ζ := fun l=>(p (k+1) l).1
  let t := fun l=>(p k l).1
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h (p k)
  let c := fun l=>shiftedFlowInput T f w r h (ξ l,l)
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv t L-A (0,1))/A (1,0)
  let vc := (v,comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L))
  let S := comparatorSpatialBudget U
  let M := fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G
  let X := Kmesh*(U.δ/r)
  let Y := (2*Kmesh+2*Cl)*(1+U.δ/r)
  let dp := deriv (p (k+1)) L
  have hks : k+1≤N := by omega
  have edge := (chart.2.2.2 k hk).1
  have hl := edge.targetRoom.2
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have pd := motion.points (k+1) hks
  have Sp : 0≤S := by unfold S comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
  have X0 : 0≤X := by unfold X; have := valid.1; positivity
  have Y0 : 0≤Y := by unfold Y; have := valid.1; positivity
  have M1 : 1≤M := by
    unfold M fixedRadiusFibreVelocityBudget
    have a : 0≤(1+S)*(X+Y) := by positivity
    change 1≤1+(1+S)*(X+Y)+Kflow*r+G
    linarith only [a,mul_nonneg Kf0 rp.le,G0]
  have M0 := zero_le_one.trans M1
  have dξ : HasDerivWithinAt ξ v I L := edge.derivative.1
  have ξmem : (ξ L,L)∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have ξnear : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈D := by
    filter_upwards [edge.targetGerm] with l hl
    have a := (inverse.source (t l,l) hl).1
    exact ⟨⟨a.1.le,a.2.le⟩,hl.2⟩
  have cD : HasDerivWithinAt c vc I L := dξ.prodMk (moving_shifted_flow_height_derivative geom ξmem ξnear dξ)
  have vB0 := aligned_comparator_source_motion valid rp r1 hp h1 Cl0 Km0 edge
  have vB : |v|≤Y*r^2 := by
    change |v|≤(2*Kmesh+2*Cl)*r^2*(1+ξ L/r) at vB0
    refine vB0.trans ?_
    unfold Y
    have e := div_le_div_of_nonneg_right ξmem.1.2 rp.le
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤(2*Kmesh+2*Cl)*r^2 by positivity)]
  have Cbound : ‖vc‖≤M*r^2 := by
    have s := comparator_flow_slope_bound valid rp r1 geom ξmem
    have q := param (ξ L,L) ξmem
    apply norm_prod_le_iff.mpr
    constructor
    · exact vB.trans (mul_le_mul_of_nonneg_right (by
        change Y≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,Sp,G0,mul_nonneg Sp (add_nonneg X0 Y0),mul_nonneg Kf0 rp.le]) (sq_nonneg r))
    · change |comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)|≤M*r^2
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have e := mul_le_mul s vB (abs_nonneg _) Sp
      have b : S*Y+Kflow*r≤M := by
        change S*Y+Kflow*r≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,G0,mul_nonneg Sp X0]
      nlinarith only [e,q,mul_le_mul_of_nonneg_right b (sq_nonneg r)]
  have baseD : HasDerivAt ζ dp.1 L := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pd
  have baseB : |dp.1|≤X*r^2 := by
    rw [←baseD.deriv]
    have e := (motion.base (k+1) hks).2
    change |deriv ζ L|≤Kmesh*r*ζ L at e
    refine e.trans ((mul_le_mul_of_nonneg_left (motion.room (k+1) hks).1.2 (mul_nonneg Km0 rp.le)).trans_eq ?_)
    unfold X
    field_simp [rp.ne']
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pd
  have yd : HasDerivWithinAt (fun l=>(p (k+1) l).2) dp.2 I L := dy.hasDerivWithinAt
  have hd := moving_shifted_flow_height_derivative (T:=T) (h:=h) geom (motion.room (k+1) hks)
    (motion.germ (k+1) hks) baseD.hasDerivWithinAt
  have ed := (yd.sub hd).div_const (r^2)
  let err := movingFiniteError T f w r h (p (k+1))
  have eD : HasDerivWithinAt err ((dp.2-(comparatorFlowSlope f w r (ζ L,L)*dp.1+
      comparatorFlowDetuning U f w (ζ L,L)))/r^2) I L := ed
  have erB : |derivWithin err I L|≤G := by
    have e : |derivWithin err I L|≤G*(h*r)^2 := gap.derivative (k+1) hks
    have H1 : h*r≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
    exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hp.le rp.le) H1 (n:=2)) G0])
  have yEq : dp.2=comparatorFlowSlope f w r (ζ L,L)*dp.1+comparatorFlowDetuning U f w (ζ L,L)+r^2*derivWithin err I L := by
    rw [eD.derivWithin uid]
    field_simp [rp.ne']
    ring
  have Pbound : ‖dp‖≤M*r^2 := by
    apply norm_prod_le_iff.mpr
    constructor
    · exact baseB.trans (mul_le_mul_of_nonneg_right (by
        change X≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,G0,mul_nonneg Sp (add_nonneg X0 Y0),mul_nonneg Kf0 rp.le]) (sq_nonneg r))
    · rw [Real.norm_eq_abs,yEq]
      refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
      have a := mul_le_mul (comparator_flow_slope_bound valid rp r1 geom (motion.room (k+1) hks)) baseB (abs_nonneg _) Sp
      have b := param _ (motion.room (k+1) hks)
      have c := mul_le_mul_of_nonneg_left erB (sq_nonneg r)
      have mb : S*X+Kflow*r+G≤M := by
        change S*X+Kflow*r+G≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,mul_nonneg Sp Y0]
      change |comparatorFlowSlope f w r (ζ L,L)| * |dp.1|+|comparatorFlowDetuning U f w (ζ L,L)|+
        r^2*|derivWithin err I L|≤_
      nlinarith only [a,b,c,mul_le_mul_of_nonneg_right mb (sq_nonneg r)]
  have pb : chordDirectionWeight (r^2) (dp,1)≤M*r^2 := by
    apply max_le Pbound
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact le_mul_of_one_le_left (sq_nonneg r) M1
  have cb : chordDirectionWeight (r^2) (vc,1)≤M*r^2 := by
    apply max_le Cbound
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact le_mul_of_one_le_left (sq_nonneg r) M1
  have pr := edge.numericalRoom
  have cr : ‖c L‖<d/2 := edge.source.2.2.2.1
  have pn : ∀ᶠ l in 𝓝[I] L,‖p (k+1) l‖<d/2 :=
    (pd.continuousAt.norm.eventually_lt continuousAt_const pr).filter_mono nhdsWithin_le_nhds
  have cn : ∀ᶠ l in 𝓝[I] L,‖c l‖<d/2 := ξnear.mono fun l hl=>inverse.projected.room _ hl
  have near : ∀ᶠ l in 𝓝[I] L,‖p (k+1) l‖≤d/2 ∧ ‖c l‖≤d/2 := (pn.and cn).mono fun _ h=>⟨h.1.le,h.2.le⟩
  intro proj projB
  have col := moving_physical_fibre_column (w:=w) hp.le C0 (mul_nonneg M0 (sq_nonneg r))
    jets hl pr.le cr.le near pd.hasDerivWithinAt cD pb cb proj projB
  let F := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h (p (k+1)) (p k) proj
  have d : HasDerivWithinAt F _ I L := col.1
  exact ⟨d.differentiableWithinAt.hasDerivWithinAt,by rw [d.derivWithin uid]; exact col.2.trans_eq (by unfold M; ring)⟩

/-- Uniform actual two-source fibre-column readback. No new jet
assumption is imposed on an R35 graph: the mixed physical stage
estimate is supplied by the preceding theorem. Taking a smaller
fixed positive step ceiling is legitimate in this fixed-r limit
and does not change the step, selector, phase, or section. -/
theorem uniform_actual_retained_fixed_radius_fibre_columns {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {d r B Cl Kmesh Kflow G : ℝ}
    (valid : U.valid) (dp : 0<d) (rp : 0<r) (r1 : r≤1) (B1 : 1≤B)
    (rows : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G) :
    ∃ H0>0,∃ C>0,H0≤1 ∧ ∀ (w : Wing) (f : Selection) (h : ℝ) (L : ℝ)
      (N : ℕ) (p : ℕ→ℝ→Plane) (Cx Cmult : ℝ),
      h∈Ioc 0 H0 →
      ActualFlowComparatorGeometry U f w r →
      (∀ z∈comparatorRectangle U,|comparatorFlowDetuning U f w z|≤Kflow*r^3) →
      ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl →
      ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p →
      FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p →
      RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
        (Icc U.Llo U.Lhi) L (h*r) G N →
      ∀ k<N,∀ proj : Plane→L[ℝ] ℝ, (∀ v,|proj v|≤‖v‖) →
        let I := Icc U.Llo U.Lhi
        let F := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h (p (k+1)) (p k) proj
        HasDerivWithinAt F (derivWithin F I L) I L ∧ |derivWithin F I L|≤C*h^2*r^2 := by
  obtain ⟨H,Hp,D,Dp,H1,j⟩ := uniform_actual_physical_fibre_mixed_column (ρ:=ρ) U dp B1 rows inv weights
  let M := fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G
  have Sp : 0≤comparatorSpatialBudget U := by
    unfold comparatorSpatialBudget
    have := valid.1
    have := detuningWidth_nonneg U
    positivity
  have Mp : 0<M := by unfold M fixedRadiusFibreVelocityBudget; have := valid.1; positivity
  refine ⟨H,Hp,D*M,mul_pos Dp Mp,H1,?_⟩
  intro w f h L N p Cx Cmult hh geom param inverse chart motion gap k hk proj projB
  exact actual_retained_fixed_radius_fibre_columns valid rp r1 hh.1 (hh.2.trans H1) Cl0 Km0 Kf0 G0 Dp.le
    geom param inverse (j r ⟨rp,r1⟩ h hh w) chart motion gap hk proj projB

/-- Literal occurrence of both certified fibre columns in the
actual retained multiplier, not a reference multiplier. -/
theorem retained_actual_multiplier_fibre_readback {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h : ℝ)
    (p q : ℝ→Plane) (l : ℝ) :
    let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q l
    let c := shiftedFlowInput T f w r h (ξ,l)
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q l=
      finiteComparatorMultiplier
        (averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) c l (1,0))
        (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l)
        (averagedPhysicalColumn F (.snd ℝ ℝ ℝ) (p l) c l (1,0))
        (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l)
        (averagedComparatorSlope f w r (p l).1 ξ l) := rfl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
