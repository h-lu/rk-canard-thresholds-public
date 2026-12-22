module
public import RKPilot.GeneralTableau.MatchedCommonPhysicalChordJets

/-! R28. Integrate the actual mixed stage columns and comparator
slope on moving two-input chords. The derivatives are within the
original detuning interval, including its faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit
open scoped Topology ContDiff BigOperators
noncomputable section

theorem chord_average_abs_bound {f : ℝ→ℝ} {K : ℝ}
    (reg : ContinuousOn f (Icc 0 1)) (bound : ∀ s∈Icc (0:ℝ) 1, |f s|≤K) :
    |∫ s in (0:ℝ)..1,f s|≤K := by
  have c : ContinuousOn f (uIcc 0 1) := by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact reg
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
  have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (c.abs.intervalIntegrable (μ:=volume)) (intervalIntegrable_const (c:=K)) bound
  simpa using e

theorem finiteChord_same_parameter (p q : Plane) (L s : ℝ) :
    finiteChord (p,L) (q,L) s=(comparatorChord p q s,L) := by
  have e : finiteChord p q s=comparatorChord p q s := by unfold finiteChord comparatorChord; module
  apply Prod.ext
  · exact e
  · change (1-s)*L+s*L=L
    ring

theorem finiteChord_real_same_parameter (p q L s : ℝ) :
    finiteChord (p,L) (q,L) s=((1-s)*q+s*p,L) := by
  apply Prod.ext
  · rfl
  · change (1-s)*L+s*L=L
    ring

theorem chord_weight_convex {ν M : ℝ} {a b : Plane}
    (aB : chordDirectionWeight ν (a,1)≤M) (bB : chordDirectionWeight ν (b,1)≤M)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    chordDirectionWeight ν (finiteChord (a,1) (b,1) s)≤M := by
  have a0 : ‖a‖≤M := (le_max_left ..).trans aB
  have b0 : ‖b‖≤M := (le_max_left ..).trans bB
  have n : ‖finiteChord a b s‖≤M := by
    have e := finiteChord_mem (convex_closedBall (0:Plane) M)
      (show a∈closedBall 0 M from mem_closedBall_zero_iff.mpr a0)
      (show b∈closedBall 0 M from mem_closedBall_zero_iff.mpr b0) hs
    exact mem_closedBall_zero_iff.mp e
  have z : finiteChord ((a,1):Plane×ℝ) (b,1) s=(finiteChord a b s,1) := by
    apply Prod.ext
    · rfl
    · change (1-s)*1+s*1=1; ring
  rw [z]
  exact max_le n ((le_max_right ..).trans aB)

def physicalChordDomain (U : Uniform) (d : ℝ) : Set (Plane×ℝ) :=
  closedBall (0:Plane) (d/2) ×ˢ Icc U.Llo U.Lhi

def physicalColumnDifferential (F : Plane×ℝ→Plane) (proj : Plane→L[ℝ] ℝ)
    (v : Plane) (z : Plane×ℝ) : (Plane×ℝ)→L[ℝ] ℝ :=
  (proj.comp (ContinuousLinearMap.apply ℝ Plane ((v,0):Plane×ℝ))).comp (fderiv ℝ (fderiv ℝ F) z)

theorem physical_column_differential_apply (F : Plane×ℝ→Plane) (proj : Plane→L[ℝ] ℝ)
    (v : Plane) (z a : Plane×ℝ) :
    physicalColumnDifferential F proj v z a=proj (secondVariation F z a (v,0)) := by
  rw [SecondVariation.apply_eq]
  rfl

theorem physical_column_differential {F : Plane×ℝ→Plane} {z : Plane×ℝ}
    (reg : ContDiffAt ℝ 2 F z) (proj : Plane→L[ℝ] ℝ) (v : Plane) :
    HasFDerivAt (fun z=>proj (fderiv ℝ F z (v,0))) (physicalColumnDifferential F proj v z) z := by
  let J := proj.comp (ContinuousLinearMap.apply ℝ Plane ((v,0):Plane×ℝ))
  exact J.hasFDerivAt.comp z ((reg.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).hasFDerivAt

theorem physical_column_differential_continuous {F : Plane×ℝ→Plane} {D : Set (Plane×ℝ)}
    (reg : ∀ z∈D, ContDiffAt ℝ 2 F z) (proj : Plane→L[ℝ] ℝ) (v : Plane) :
    ContinuousOn (physicalColumnDifferential F proj v) D := by
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ F)) D := fun z hz=>
    (((reg z hz).fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuousAt.continuousWithinAt
  exact continuousOn_const.clm_comp h

set_option maxHeartbeats 2000000 in
theorem moving_physical_chord_column {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {d r h C M L : ℝ} {p c : ℝ→Plane} {dp dc : Plane}
    (hp : 0≤h) (C0 : 0≤C) (_M0 : 0≤M)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h C)
    (hl : L∈Icc U.Llo U.Lhi) (pr : ‖p L‖≤d/2) (cr : ‖c L‖≤d/2)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, ‖p l‖≤d/2 ∧ ‖c l‖≤d/2)
    (pd : HasDerivWithinAt p dp (Icc U.Llo U.Lhi) L)
    (cd : HasDerivWithinAt c dc (Icc U.Llo U.Lhi) L)
    (pB : chordDirectionWeight (r^2) (dp,1)≤M) (cB : chordDirectionWeight (r^2) (dc,1)≤M)
    (proj : Plane→L[ℝ] ℝ) (projB : ∀ u, |proj u|≤‖u‖) (v : Plane) :
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let Dv := ∫ s in (0:ℝ)..1, proj (secondVariation F (comparatorChord (p L) (c L) s,L)
      (finiteChord (dp,1) (dc,1) s) (v,0))
    HasDerivWithinAt (fun l=>averagedPhysicalColumn F proj (p l) (c l) l v) Dv
      (Icc U.Llo U.Lhi) L ∧ |Dv|≤C*h*M*‖v‖ := by
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let I := Icc U.Llo U.Lhi
  let D := physicalChordDomain U d
  let a := fun l=>(p l,l)
  let b := fun l=>(c l,l)
  let A := physicalColumnDifferential F proj v
  let G := fun z=>proj (fderiv ℝ F z (v,0))
  have compact : IsCompact D := isCompact_closedBall .. |>.prod isCompact_Icc
  have conv : Convex ℝ D := (convex_closedBall ..).prod (convex_Icc ..)
  have reg (z : Plane×ℝ) (hz : z∈D) : ContDiffAt ℝ 2 F z :=
    jets.regular w z.2 hz.2 z.1 (mem_closedBall_zero_iff.mp hz.1)
  have der (z : Plane×ℝ) (hz : z∈D) : HasFDerivWithinAt G (A z) D z :=
    (physical_column_differential (reg z hz) proj v).hasFDerivWithinAt
  have cont : ContinuousOn A D := physical_column_differential_continuous reg proj v
  have ha : a L∈D := ⟨mem_closedBall_zero_iff.mpr pr,hl⟩
  have hb : b L∈D := ⟨mem_closedBall_zero_iff.mpr cr,hl⟩
  have n : ∀ᶠ l in 𝓝[I] L,a l∈D ∧ b l∈D := by
    filter_upwards [near,self_mem_nhdsWithin] with l h hl
    exact ⟨⟨mem_closedBall_zero_iff.mpr h.1,hl⟩,⟨mem_closedBall_zero_iff.mpr h.2,hl⟩⟩
  have e := finite_chord_average_derivative compact conv der cont ha hb n
    (pd.prodMk (hasDerivAt_id' L).hasDerivWithinAt) (cd.prodMk (hasDerivAt_id' L).hasDerivWithinAt)
  have eq (l : ℝ) (s : ℝ) : finiteChord (a l) (b l) s=(comparatorChord (p l) (c l) s,l) := finiteChord_same_parameter .. 
  change HasDerivWithinAt (fun l=>∫ s in (0:ℝ)..1,proj (fderiv ℝ F (finiteChord (a l) (b l) s) (v,0)))
    (∫ s in (0:ℝ)..1,physicalColumnDifferential F proj v (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)) I L at e
  simp_rw [eq,physical_column_differential_apply] at e
  refine ⟨e,?_⟩
  have cA : ContinuousOn (fun s=>A (finiteChord (a L) (b L) s)) (Icc 0 1) :=
    cont.comp (finiteChord_continuous _ _).continuousOn (fun s hs=>finiteChord_mem conv ha hb hs)
  have cint := cA.clm_apply (finiteChord_continuous ((dp,1):Plane×ℝ) (dc,1)).continuousOn
  have bound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      |A (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)|≤C*h*M*‖v‖ := by
    have mem := finiteChord_mem conv ha hb hs
    rw [eq] at mem
    rw [show A (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)=_ from physical_column_differential_apply ..,eq]
    apply (projB _).trans
    have hess := jets.hessian w L hl _ (mem_closedBall_zero_iff.mp mem.1)
      (finiteChord (dp,1) (dc,1) s) (v,0)
    have wv : chordDirectionWeight (r^2) (v,0)=‖v‖ := by simp [chordDirectionWeight]
    rw [wv] at hess
    exact hess.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chord_weight_convex pB cB hs) (mul_nonneg C0 hp)) (norm_nonneg _))
  have B := chord_average_abs_bound cint bound
  change |∫ s in (0:ℝ)..1,physicalColumnDifferential F proj v (finiteChord (a L) (b L) s) (finiteChord (dp,1) (dc,1) s)|≤_ at B
  simp_rw [physical_column_differential_apply,eq] at B
  exact B

-- Exact continuous differential of the rational comparator slope.
def comparatorSlopeU (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  1/comparatorFast f w r p-
    (p.1-outward w*r^2*p.2)*((2*p.1-comparatorFlowSlope f w r p)/r^2)/(comparatorFast f w r p)^2

def comparatorSlopeL (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  -(outward w*r^2)/comparatorFast f w r p+
    (p.1-outward w*r^2*p.2)*(comparatorFlowDetuning U f w p/r^2)/(comparatorFast f w r p)^2

def comparatorSlopeDifferential (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : Plane→L[ℝ] ℝ :=
  comparatorColumns (comparatorSlopeU f w r p) (comparatorSlopeL U f w r p)

theorem comparator_slope_continuousOn {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (geom : ActualFlowComparatorGeometry U f w r) :
    ContinuousOn (comparatorFlowSlope f w r) (comparatorRectangle U) := by
  unfold comparatorFlowSlope
  exact (continuousOn_fst.sub (continuousOn_const.mul continuousOn_snd)).div
    ((continuousOn_fst.pow 2 |>.sub geom.continuous).div_const _) (fun q hq=>
      ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (geom.fast q hq).1))

theorem actual_comparator_slope_differential {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (geom : ActualFlowComparatorGeometry U f w r) :
    (∀ p∈comparatorRectangle U,HasFDerivWithinAt (comparatorFlowSlope f w r)
      (comparatorSlopeDifferential U f w r p) (comparatorRectangle U) p) ∧
      ContinuousOn (comparatorSlopeDifferential U f w r) (comparatorRectangle U) := by
  let D := comparatorRectangle U
  let A := comparatorFast f w r
  let N := fun p : Plane=>p.1-outward w*r^2*p.2
  let Y := orientedFlowHeight f w
  have nz (p : Plane) (hp : p∈D) : A p≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (geom.fast p hp).1)
  have ac : ContinuousOn A D := (continuousOn_fst.pow 2 |>.sub geom.continuous).div_const _
  have nc : ContinuousOn N D := continuousOn_fst.sub (continuousOn_const.mul continuousOn_snd)
  have yc := comparator_slope_continuousOn geom
  have uc : ContinuousOn (comparatorSlopeU f w r) D := by
    unfold comparatorSlopeU
    exact (continuousOn_const.div ac nz).sub
      ((nc.mul ((continuousOn_const.mul continuousOn_fst |>.sub yc).div_const _)).div (ac.pow 2)
        (fun p hp=>pow_ne_zero _ (nz p hp)))
  have lc : ContinuousOn (comparatorSlopeL U f w r) D := by
    unfold comparatorSlopeL
    exact (continuousOn_const.div ac nz).add
      ((nc.mul (geom.detuningCont.div_const _)).div (ac.pow 2) (fun p hp=>pow_ne_zero _ (nz p hp)))
  refine ⟨?_,?_⟩
  · intro p hp
    apply rectangle_joint_columns hp ?_ ?_ uc lc
    · intro q hq
      have id := (hasDerivAt_id' q.1).hasDerivWithinAt (s:=Icc 0 U.δ)
      have a := ((id.pow 2).sub (geom.spatial q hq)).div_const (r^2)
      have an : HasDerivWithinAt (fun u=>A (u,q.2)) ((2*q.1-comparatorFlowSlope f w r q)/r^2) (Icc 0 U.δ) q.1 := by
        convert a using 1
        · rfl
        · ring
      have nn : HasDerivWithinAt (fun u=>N (u,q.2)) 1 (Icc 0 U.δ) q.1 := id.sub_const (outward w*r^2*q.2)
      have res := nn.div an (nz q hq)
      convert res using 1
      · rfl
      · unfold comparatorSlopeU
        dsimp [A,N]
        field_simp [show comparatorFast f w r q≠0 from nz q hq]
    · intro q hq
      have id := (hasDerivAt_id' q.2).hasDerivWithinAt (s:=Icc U.Llo U.Lhi)
      have a := (((hasDerivAt_const q.2 (q.1^2)).hasDerivWithinAt).sub (geom.detuning q hq)).div_const (r^2)
      have an : HasDerivWithinAt (fun l=>A (q.1,l)) (-comparatorFlowDetuning U f w q/r^2) (Icc U.Llo U.Lhi) q.2 := by
        convert a using 1
        · rfl
        · ring
      have nn : HasDerivWithinAt (fun l=>N (q.1,l)) (-(outward w*r^2)) (Icc U.Llo U.Lhi) q.2 := by
        have e := (id.const_mul (outward w*r^2)).const_sub q.1
        rw [mul_one] at e
        exact e
      have res := nn.div an (nz q hq)
      convert res using 1
      · rfl
      · unfold comparatorSlopeL
        dsimp [A,N]
        field_simp [show comparatorFast f w r q≠0 from nz q hq]
        ring
  · unfold comparatorSlopeDifferential comparatorColumns
    exact (uc.smul continuousOn_const).add (lc.smul continuousOn_const)


set_option maxHeartbeats 2600000 in
/-- Differentiate the actual comparator slope average (not just its
pointwise integrand). The cubic polynomial bound is in the inner
coordinate of the actual numerical source. -/
theorem moving_aligned_comparator_slope_average {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target ζ : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (atζ : ζ L=p.1) (dζ : HasDerivAt ζ (deriv ζ L) L)
    (motionζ : |deriv ζ L|≤Kmesh*r*p.1)
    (nearζ : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, (ζ l,l)∈comparatorRectangle U) :
    let I := Icc U.Llo U.Lhi
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    let v := (deriv target L-A (0,1))/A (1,0)
    let de := ∫ s in (0:ℝ)..1, comparatorSlopeDifferential U f w r
      (finiteChord (ζ L,L) (ξ L,L) s) (finiteChord (deriv ζ L,1) (v,1) s)
    HasDerivWithinAt (fun l=>averagedComparatorSlope f w r (ζ l) (ξ l) l) de I L ∧
      |de|≤movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow*r^2*(6+p.1/r)^3 := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let a := fun l=>(ζ l,l)
  let b := fun l=>(ξ l,l)
  let B := comparatorSlopeDifferential U f w r
  let G := comparatorFlowSlope f w r
  let J := movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow
  have J0 : 0≤J := by unfold J movingComparatorSlopeBudget; have := detuningWidth_nonneg U; positivity
  have hl : L∈I := edge.targetRoom.2
  have ha : a L∈D := by change (ζ L,L)∈D; rw [atζ]; exact ⟨edge.numericalSource,hl⟩
  have hb : b L∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have nearξ : ∀ᶠ l in 𝓝[I] L,b l∈D := by
    filter_upwards [edge.targetGerm] with l hl
    have e := (inverse.source (target l,l) hl).1
    exact ⟨⟨e.1.le,e.2.le⟩,hl.2⟩
  have near : ∀ᶠ l in 𝓝[I] L,a l∈D∧b l∈D := nearζ.and nearξ
  have dx : HasDerivWithinAt ξ v I L := edge.derivative.1
  have da : HasDerivWithinAt a (deriv ζ L,1) I L := dζ.hasDerivWithinAt.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have db : HasDerivWithinAt b (v,1) I L := dx.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  obtain ⟨reg,cont⟩ := actual_comparator_slope_differential geom
  have compact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have conv : Convex ℝ D := (convex_Icc ..).prod (convex_Icc ..)
  have e := finite_chord_average_derivative compact conv reg cont ha hb near da db
  have eq (l : ℝ) (s : ℝ) : finiteChord (a l) (b l) s=(ξ l+s*(ζ l-ξ l),l) := by
    rw [show finiteChord (a l) (b l) s=((1-s)*ξ l+s*ζ l,l) from finiteChord_real_same_parameter ..]
    congr 1
    ring
  have efunc : (fun l=>∫ s in (0:ℝ)..1,G (finiteChord (a l) (b l) s))=
      fun l=>averagedComparatorSlope f w r (ζ l) (ξ l) l := by
    funext l
    unfold averagedComparatorSlope
    simp_rw [eq]
    rfl
  rw [efunc] at e
  refine ⟨e,?_⟩
  have cB : ContinuousOn (fun s=>B (finiteChord (a L) (b L) s)) (Icc 0 1) :=
    cont.comp (finiteChord_continuous _ _).continuousOn (fun s hs=>finiteChord_mem conv ha hb hs)
  have cint := cB.clm_apply (finiteChord_continuous ((deriv ζ L,1):Plane) (v,1)).continuousOn
  apply chord_average_abs_bound cint
  intro s hs
  let u := fun l=>finiteChord (a l) (b l) s
  let u' := finiteChord ((deriv ζ L,1):Plane) (v,1) s
  have du : HasDerivWithinAt u u' I L := (db.const_smul (1-s)).add (da.const_smul s)
  have um : u L∈D := finiteChord_mem conv ha hb hs
  have nu : ∀ᶠ l in 𝓝[I] L,u l∈D := near.mono fun l hl=>finiteChord_mem conv hl.1 hl.2 hs
  let I' := I∩{l | u l∈D}
  have der := (reg _ um).comp_hasDerivWithinAt (f:=u) L (du.mono inter_subset_left)
    (show MapsTo u I' D from fun l hl=>hl.2)
  have same : I'=ᶠ[𝓝 L] I := by
    filter_upwards [eventually_nhdsWithin_iff.mp nu] with l hyp
    change (l∈I ∧ u l∈D) ↔ l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  have d := der.congr_set same
  obtain ⟨v',d',est⟩ := actual_aligned_chord_slope_derivative valid rp r1 hp h1 Cl0 Km0 Kf0
    geom param inverse edge atζ dζ motionζ nearζ s hs
  have sameU : (G ∘ u)=(fun l=>comparatorFlowSlope f w r ((1-s)*ξ l+s*ζ l,l)) := by
    funext l
    change G (finiteChord (a l) (b l) s)=_
    rw [show finiteChord (a l) (b l) s=((1-s)*ξ l+s*ζ l,l) from finiteChord_real_same_parameter ..]
  rw [sameU] at d
  have unique := uniqueDiffOn_Icc valid.2.1 L hl
  have val : B (u L) u'=v' := (d.derivWithin unique).symm.trans (d'.derivWithin unique)
  change |B (u L) u'|≤_
  rw [val]
  have gap := (abs_le.mp edge.source.2.1).2
  have scale : h*r^2≤r := (mul_le_of_le_one_left (sq_nonneg r) h1).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le])
  have ξup : ξ L≤p.1+5*r := by linarith only [gap,scale]
  have ξ0 : 0≤ξ L := hb.1.1
  have ζ0 : 0≤ζ L := ha.1.1
  have a0 : 0≤(1-s)*ξ L+s*ζ L := add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ξ0) (mul_nonneg hs.1 ζ0)
  have aup : (1-s)*ξ L+s*ζ L≤p.1+5*r := by
    rw [atζ]
    nlinarith only [mul_le_mul_of_nonneg_left ξup (sub_nonneg.mpr hs.2),mul_nonneg hs.1 rp.le]
  have pB : 1+((1-s)*ξ L+s*ζ L)/r≤6+p.1/r := by
    have b := (div_le_div_iff_of_pos_right rp).mpr aup
    rw [show (p.1+5*r)/r=p.1/r+5 by field_simp [rp.ne']] at b
    linarith only [b]
  exact est.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pB 3) (mul_nonneg J0 (sq_nonneg r)))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
