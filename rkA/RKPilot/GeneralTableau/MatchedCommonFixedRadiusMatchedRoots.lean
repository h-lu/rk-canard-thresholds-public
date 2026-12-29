module
public import RKPilot.GeneralTableau.MatchedCommonActualFlowCenterSlope
import all RKPilot.GeneralTableau.IndependentMapSlope

/-! R39. The actual same-selection two-wing roots at fixed radius,
on a literal center window. The missing geometric issue is explicit:
the R08--R38 existential aggregates do not retain the original
center-window clause. No root or transverse slope is assumed in
the construction of the window data. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

theorem canonical_center_and_coefficient_zero {ρ : Radii} {n : ℕ} (T : Table n) :
    center (canonicalDatum ρ)=0 ∧ coefficient (canonicalDatum ρ) T=0 := by
  simp [canonicalDatum,center,coefficient]

/-- A quantitative flow root window for the actual continuous
selection. The detuning room is exactly the paper's center-window
condition in the canonical case. -/
structure ActualCanonicalFlowWindow (U : Uniform) (f : Selection) (r CW : ℝ) : Prop where
  radius : 0<r
  width : 0<CW
  interior : ∀ L, |L|≤CW*r → L∈Ioo U.Llo U.Lhi
  margin : 15/U.δ^2<actualFlowCenterLower U*CW
  zeroValue : |detuningSplit f r 0|≤(15/U.δ^2)*r^4
  slope : ∀ L∈Icc U.Llo U.Lhi,
    HasDerivWithinAt (detuningSplit f r) (derivWithin (detuningSplit f r) (Icc U.Llo U.Lhi) L)
      (Icc U.Llo U.Lhi) L ∧
    actualFlowCenterLower U*r^3≤derivWithin (detuningSplit f r) (Icc U.Llo U.Lhi) L

/-- Uniform before r,f and the wings, from the true continuous
parameter response. Zero-detuning interior room is an explicit
geometric hypothesis, not a conclusion of the R38 aggregate. -/
theorem actual_canonical_flow_window {U : Uniform} {Kflow : ℝ}
    (valid : U.valid) (room : (0:ℝ)∈Ioo U.Llo U.Lhi) (Kf0 : 0≤Kflow) :
    ∃ R>0,∃ CW>0, ∀ r∈Ioc 0 R, ∀ f : Selection,
      (∀ w,ActualFlowComparatorGeometry U f w r) →
      (∀ w p,p∈comparatorRectangle U → |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      ActualCanonicalFlowWindow U f r CW := by
  obtain ⟨R0,R0p,_,slope⟩ := actual_flow_split_detuning_lower valid Kf0
  let c := actualFlowCenterLower U
  let C := 15/U.δ^2
  let CW := (C+1)/c
  have cp : 0<c := by unfold c actualFlowCenterLower; positivity
  have C0 : 0≤C := by unfold C; positivity
  have CWp : 0<CW := by unfold CW; positivity
  let R := min R0 (min (-U.Llo/(2*CW)) (U.Lhi/(2*CW)))
  have Rp : 0<R := lt_min R0p (lt_min (div_pos (neg_pos.mpr room.1) (by positivity)) (div_pos room.2 (by positivity)))
  refine ⟨R,Rp,CW,CWp,?_⟩
  intro r hr f geom param
  have win (L : ℝ) (hL : |L|≤CW*r) : L∈Ioo U.Llo U.Lhi := by
    have lo := (le_div_iff₀ (show 0<2*CW by positivity)).mp
      (hr.2.trans ((min_le_right ..).trans (min_le_left ..)))
    have hi := (le_div_iff₀ (show 0<2*CW by positivity)).mp
      (hr.2.trans ((min_le_right ..).trans (min_le_right ..)))
    exact ⟨by nlinarith only [(abs_le.mp hL).1,lo,room.1],by nlinarith only [(abs_le.mp hL).2,hi,room.2]⟩
  have mg : C<c*CW := by unfold CW; rw [mul_div_cancel₀ _ cp.ne']; linarith
  exact ⟨hr.1,CWp,win,mg,(actual_canonical_flow_split_zero valid hr.1 ⟨room.1.le,room.2.le⟩ geom).2,
    slope r ⟨hr.1,hr.2.trans (min_le_left ..)⟩ f geom param⟩

/-- A quantitative increase statement for the literal split of a
Selection, in the actual L variable. -/
theorem actual_split_increase {U : Uniform} {M : Selection} {r c x y : ℝ}
    (slope : ∀ L∈Icc U.Llo U.Lhi,
      HasDerivWithinAt (detuningSplit M r) (derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L)
        (Icc U.Llo U.Lhi) L ∧ c*r^3≤derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L)
    (hx : x∈Icc U.Llo U.Lhi) (hy : y∈Icc U.Llo U.Lhi) (xy : x≤y) :
    c*r^3*(y-x)≤detuningSplit M r y-detuningSplit M r x := by
  obtain ⟨z,hz,e⟩ := IndependentWings.closed_interval_secant (fun l hl=>(slope l hl).1) hx hy
  have hz' := (convex_Icc ..).ordConnected.uIcc_subset hx hy hz
  rw [e]
  exact mul_le_mul_of_nonneg_right (slope z hz').2 (sub_nonneg.mpr xy)

/-- An actual simple root in the canonical window, with the
derivative taken in physical lambda. There is no root premise. -/
theorem actual_canonical_simple_root_from_bracket {ρ : Radii} {U : Uniform} {M : Selection}
    {r c CW : ℝ} (_valid : U.valid) (rp : 0<r) (cp : 0<c) (CWp : 0<CW)
    (win : ∀ L, |L|≤CW*r → L∈Ioo U.Llo U.Lhi)
    (left : detuningSplit M r (-CW*r)<0) (right : 0<detuningSplit M r (CW*r))
    (slope : ∀ L∈Icc U.Llo U.Lhi,
      HasDerivWithinAt (detuningSplit M r) (derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L)
        (Icc U.Llo U.Lhi) L ∧ c*r^3≤derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L) :
    ∃ L∈Icc (-CW*r) (CW*r),detuningSplit M r L=0 ∧ simple (canonicalDatum ρ) M r CW c (r^2*L) := by
  let I := Icc U.Llo U.Lhi
  let F := detuningSplit M r
  have CW0 := mul_pos CWp rp
  have lo := win (-CW*r) (by rw [neg_mul,abs_neg,abs_of_pos CW0])
  have hi := win (CW*r) (by rw [abs_of_pos CW0])
  have sub : Icc (-CW*r) (CW*r)⊆I := Icc_subset_Icc lo.1.le hi.2.le
  have fc : ContinuousOn F I := fun l hl=>(slope l hl).1.continuousWithinAt
  obtain ⟨L,hL,z⟩ := intermediate_value_Icc (by linarith only [CW0] : -CW*r≤CW*r)
    (fc.mono sub) (show (0:ℝ)∈Icc (F (-CW*r)) (F (CW*r)) from ⟨left.le,right.le⟩)
  have absL : |L|≤CW*r := abs_le.mpr ⟨by linarith only [hL.1],hL.2⟩
  have inI := sub hL
  have Li := win L absL
  have cancel : r^2*L/r^2=L := by field_simp [rp.ne']
  have pl : r^2*L∈Ioo (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨mul_lt_mul_of_pos_left Li.1 (sq_pos_of_pos rp),mul_lt_mul_of_pos_left Li.2 (sq_pos_of_pos rp)⟩
  have root0 : center (canonicalDatum ρ)=0 := by simp [canonicalDatum,center]
  refine ⟨L,hL,z,⟨⟨?_,z⟩,?_,?_⟩⟩
  · unfold inWindow
    rw [cancel,root0,sub_zero]
    exact absL
  · have e := (slope L inI).1
    rw [←cancel] at e
    have d := fixed_radius_physical_detuning_column rp (show r^2*L∈fixedRadiusPhysicalDetuning U r from ⟨pl.1.le,pl.2.le⟩) e
    rw [show (fun l=>F (l/r^2))=split M r from funext (fun l=>by unfold F detuningSplit; rw [show r^2*(l/r^2)=l by field_simp [rp.ne']])] at d
    have q := (d.hasDerivAt (Icc_mem_nhds pl.1 pl.2)).deriv
    rw [q,cancel]
    apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
    nlinarith only [(slope L inI).2]
  · intro mu hm
    have a : |mu/r^2|≤CW*r := by
      have e := hm.1
      unfold inWindow at e
      rwa [root0,sub_zero] at e
    have im := win (mu/r^2) a
    have mi : mu/r^2∈I := ⟨im.1.le,im.2.le⟩
    have fm : F (mu/r^2)=0 := by unfold F detuningSplit; rw [show r^2*(mu/r^2)=mu by field_simp [rp.ne']]; exact hm.2
    have strict : StrictMonoOn F I := by
      intro x hx y hy xy
      have b := actual_split_increase slope hx hy xy.le
      nlinarith only [b,mul_pos (mul_pos cp (pow_pos rp 3)) (sub_pos.mpr xy)]
    have eq := strict.injOn mi inI (fm.trans z.symm)
    calc mu=r^2*(mu/r^2) := by field_simp [rp.ne']
      _=r^2*L := by rw [eq]

/-- Both flow endpoint signs are quantitative; the finite value at
zero is not identified with zero. -/
theorem actual_canonical_flow_window_bracket {U : Uniform} {f : Selection} {r CW : ℝ}
    (data : ActualCanonicalFlowWindow U f r CW) :
    detuningSplit f r (-CW*r)≤-(actualFlowCenterLower U*CW-15/U.δ^2)*r^4 ∧
    (actualFlowCenterLower U*CW-15/U.δ^2)*r^4≤detuningSplit f r (CW*r) := by
  have CWp := mul_pos data.width data.radius
  have a := data.interior (-CW*r) (by rw [neg_mul,abs_neg,abs_of_pos CWp])
  have b := data.interior (CW*r) (by rw [abs_of_pos CWp])
  have o := data.interior 0 (by simpa using CWp.le : |(0:ℝ)|≤CW*r)
  have e := actual_split_increase data.slope ⟨a.1.le,a.2.le⟩ ⟨o.1.le,o.2.le⟩ (by linarith only [CWp] : -CW*r≤0)
  have d := actual_split_increase data.slope ⟨o.1.le,o.2.le⟩ ⟨b.1.le,b.2.le⟩ CWp.le
  exact ⟨by nlinarith only [e,(abs_le.mp data.zeroValue).2],by nlinarith only [d,(abs_le.mp data.zeroValue).1]⟩

set_option maxHeartbeats 3000000 in
/-- Actual same-selection simple roots at fixed r for a sufficiently
small positive step. Neither the numerical root nor the flow root
is a hypothesis. The window data are furnished by the actual
continuous response theorem above when the original geometric
center room is retained. This is not yet the uniform-in-tableau
fixed-r coefficient/root expansion of StatementA. -/
theorem actual_fixed_radius_same_selection_roots {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {r d H E CW : ℝ}
    {S : Wing→ℝ→Plane→ℝ} {V : Wing→Plane→ℝ}
    {a : Wing→ℝ→ℝ→ℝ} {N : Wing→ℝ→ℝ→ℕ}
    (valid : U.valid) (Hp : 0<H) (Ep : 0<E)
    (flow : ActualCanonicalFlowWindow U f r CW)
    (limits : ∀ w, ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U f w d r H E (S w) (V w) (a w) (N w)) :
    ∃ lamf,simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lamf ∧
    ∃ Hstar∈Ioc 0 H, ∃ Croot>0,
      ∀ h∈Ioc 0 Hstar, let m := gluedSelection T (canonicalDatum ρ) φ U d r h (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
      ∃ lamm,simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) lamm ∧
        |lamm-lamf|≤Croot*h^2 ∧
        ActualFixedRadiusSplitResponse (ρ:=ρ) T φ U f d r h E (fun w=>S w h) V (fun w=>a w h) (fun w=>N w h) := by
  let I := Icc U.Llo U.Lhi
  let c := actualFlowCenterLower U
  let margin := c*CW-15/U.δ^2
  let χ := fun w=>fixedRadiusStoppedAnchor T U f w r (V w)
  let cn := fun w h=>normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w h) (a w h) (N w h) 0)
  have rp := flow.radius
  have cp : 0<c := by unfold c actualFlowCenterLower; positivity
  have mp : 0<margin := sub_pos.mpr flow.margin
  have flowBracket := actual_canonical_flow_window_bracket flow
  have fs : ∀ L∈I, HasDerivWithinAt (detuningSplit f r) (derivWithin (detuningSplit f r) I L) I L ∧
      (c/2)*r^3≤derivWithin (detuningSplit f r) I L := fun L hl=>
    ⟨(flow.slope L hl).1,by nlinarith only [(flow.slope L hl).2,mul_pos cp (pow_pos rp 3)]⟩
  obtain ⟨Lf,Lfmem,Lfz,Lfroot⟩ := actual_canonical_simple_root_from_bracket (ρ:=ρ) valid rp
    (show 0<c/2 by positivity) flow.width flow.interior
    (show detuningSplit f r (-CW*r)<0 by linarith only [flowBracket.1,mul_pos mp (pow_pos rp 4)])
    (show 0<detuningSplit f r (CW*r) by linarith only [flowBracket.2,mul_pos mp (pow_pos rp 4)]) fs
  have each (w : Wing) : ∃ M>0, ∀ L∈I, |χ w L|≤M ∧ |derivWithin (χ w) I L|≤M := by
    have reg := (limits w).1
    have dr := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc valid.2.1)).mp reg |>.2
    obtain ⟨A,ba⟩ := isCompact_Icc.exists_bound_of_continuousOn reg.continuousOn
    obtain ⟨B,bb⟩ := isCompact_Icc.exists_bound_of_continuousOn dr
    refine ⟨|A|+|B|+1,by positivity,?_⟩
    intro L hl
    have x := ba L hl
    have y := bb L hl
    rw [Real.norm_eq_abs] at x y
    exact ⟨x.trans (by linarith only [le_abs_self A,abs_nonneg B]),y.trans (by linarith only [le_abs_self B,abs_nonneg A])⟩
  choose M Mp bd using each
  let B := max (M .attracting) (M .repelling)+E
  have Bp : 0<B := by unfold B; linarith only [Mp .attracting,Ep,le_max_left (M .attracting) (M .repelling)]
  let Hstar := min H (min 1 (min (margin/(4*(B+1))) (c/(4*r*(B+1)))))
  have Hsp : 0<Hstar := lt_min Hp (lt_min zero_lt_one
    (lt_min (div_pos mp (by positivity)) (div_pos cp (by positivity))))
  let Croot := 2*B*r^3/c
  have Crp : 0<Croot := by unfold Croot; positivity
  refine ⟨r^2*Lf,Lfroot,Hstar,⟨Hsp,min_le_left ..⟩,Croot,Crp,?_⟩
  intro h hh
  dsimp only
  let m := gluedSelection T (canonicalDatum ρ) φ U d r h (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
  let F := detuningSplit f r
  let G := detuningSplit m r
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have h1 : h≤1 := hh.2.trans ((min_le_right ..).trans (min_le_left ..))
  have h2 : h^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 hh.1.le]
  have comp (w : Wing) := (limits w).2.1 h hH
  have Mle (w : Wing) : M w≤max (M .attracting) (M .repelling) := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cB (w : Wing) (L : ℝ) (hl : L∈I) : |cn w h L|≤B ∧ |derivWithin (cn w h) I L|≤B := by
    obtain ⟨v,d⟩ := (comp w).bound L hl
    have x := abs_add_le (χ w L) (cn w h L-χ w L)
    rw [show χ w L+(cn w h L-χ w L)=cn w h L by ring] at x
    have y := abs_add_le (derivWithin (χ w) I L) (derivWithin (cn w h) I L-derivWithin (χ w) I L)
    rw [show derivWithin (χ w) I L+(derivWithin (cn w h) I L-derivWithin (χ w) I L)=
      derivWithin (cn w h) I L by ring] at y
    have cost := mul_le_of_le_one_right Ep.le h1
    exact ⟨x.trans (by dsimp [B]; linarith only [(bd w L hl).1,v,cost,Mle w]),
      y.trans (by dsimp [B]; linarith only [(bd w L hl).2,d,cost,Mle w])⟩
  have eq : G=fun L=>F L+h^2*r^4*(cn .repelling h L-cn .attracting h L) := by
    funext L
    have e := same_completed_center_split_identity (ρ:=ρ) (T:=T) (φ:=φ) (U:=U) (f:=f) (d:=d)
      rp hh.1 (fun w=>S w h) (fun w=>a w h) (fun w=>N w h) L
    change G L-F L=h^2*r^4*(cn .repelling h L-cn .attracting h L) at e
    linarith only [e]
  have gap (L : ℝ) (hl : L∈I) : |G L-F L|≤2*B*h^2*r^4 := by
    rw [eq,show (F L+h^2*r^4*(cn .repelling h L-cn .attracting h L)-F L)=
      h^2*r^4*(cn .repelling h L-cn .attracting h L) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤h^2*r^4)]
    have bs : |cn .repelling h L-cn .attracting h L|≤2*B :=
      (abs_sub ..).trans (by linarith only [(cB .repelling L hl).1,(cB .attracting L hl).1])
    exact (mul_le_mul_of_nonneg_left bs (by positivity : 0≤h^2*r^4)).trans_eq (by ring)
  have smallV : 2*B*h^2≤margin/2 := by
    have x := (le_div_iff₀ (show 0<4*(B+1) by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    nlinarith only [x,mul_le_mul_of_nonneg_left h2 Bp.le,hh.1.le]
  have smallD : 2*B*h^2*r≤c/2 := by
    have x := (le_div_iff₀ (show 0<4*r*(B+1) by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    nlinarith only [x,mul_le_mul_of_nonneg_left h2 (mul_nonneg Bp.le rp.le),mul_nonneg hh.1.le rp.le]
  have gs (L : ℝ) (hl : L∈I) : HasDerivWithinAt G (derivWithin G I L) I L ∧
      (c/2)*r^3≤derivWithin G I L := by
    have der (w : Wing) : HasDerivWithinAt (cn w h) (derivWithin (cn w h) I L) I L :=
      (((comp w).normalized.differentiableOn (by decide)) L hl).hasDerivWithinAt
    have e := (flow.slope L hl).1.add (((der .repelling).sub (der .attracting)).const_mul (h^2*r^4))
    change HasDerivWithinAt (fun l=>F l+h^2*r^4*(cn .repelling h l-cn .attracting h l))
      (derivWithin F I L+h^2*r^4*(derivWithin (cn .repelling h) I L-derivWithin (cn .attracting h) I L)) I L at e
    rw [←eq] at e
    have read := e.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
    refine ⟨read.symm ▸ e,?_⟩
    rw [read]
    have db : |derivWithin (cn .repelling h) I L-derivWithin (cn .attracting h) I L|≤2*B :=
      (abs_sub ..).trans (by linarith only [(cB .repelling L hl).2,(cB .attracting L hl).2])
    have low := (abs_le.mp db).1
    nlinarith only [(flow.slope L hl).2,mul_le_mul_of_nonneg_left low (show 0≤h^2*r^4 by positivity),
      mul_le_mul_of_nonneg_right smallD (pow_nonneg rp.le 3)]
  have CW0 := mul_pos flow.width rp
  have li := flow.interior (-CW*r) (by rw [neg_mul,abs_neg,abs_of_pos CW0])
  have ui := flow.interior (CW*r) (by rw [abs_of_pos CW0])
  have lo := (abs_le.mp (gap (-CW*r) ⟨li.1.le,li.2.le⟩)).2
  have hi := (abs_le.mp (gap (CW*r) ⟨ui.1.le,ui.2.le⟩)).1
  have left : G (-CW*r)<0 := by nlinarith only [lo,flowBracket.1,mul_le_mul_of_nonneg_right smallV (pow_nonneg rp.le 4),mul_pos mp (pow_pos rp 4)]
  have right : 0<G (CW*r) := by nlinarith only [hi,flowBracket.2,mul_le_mul_of_nonneg_right smallV (pow_nonneg rp.le 4),mul_pos mp (pow_pos rp 4)]
  obtain ⟨Lm,Lmmem,Lmz,Lmroot⟩ := actual_canonical_simple_root_from_bracket (ρ:=ρ) valid rp
    (show 0<c/2 by positivity) flow.width flow.interior left right gs
  have room : Icc (-CW*r) (CW*r)⊆I := Icc_subset_Icc li.1.le ui.2.le
  have fsmall := gap Lm (room Lmmem)
  change |G Lm-F Lm|≤_ at fsmall
  change G Lm=0 at Lmz
  change F Lf=0 at Lfz
  rw [Lmz,zero_sub,abs_neg] at fsmall
  have diff : c*r^3*|Lm-Lf|≤|F Lm| := by
    rcases le_total Lf Lm with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      have b := actual_split_increase flow.slope (room Lfmem) (room Lmmem) e
      change c*r^3*(Lm-Lf)≤F Lm-F Lf at b
      rw [Lfz,sub_zero] at b
      exact b.trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr e)]
      have b := actual_split_increase flow.slope (room Lmmem) (room Lfmem) e
      change c*r^3*(Lf-Lm)≤F Lf-F Lm at b
      rw [Lfz,zero_sub] at b
      simpa only [neg_sub] using b.trans (neg_le_abs _)
  have dist : |r^2*Lm-r^2*Lf|≤Croot*h^2 := by
    rw [show r^2*Lm-r^2*Lf=r^2*(Lm-Lf) by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
    unfold Croot
    have k : |Lm-Lf|≤(2*B*h^2*r^4)/(c*r^3) := by
      apply (le_div_iff₀ (mul_pos cp (pow_pos rp 3))).mpr
      rw [mul_comm]
      exact diff.trans fsmall
    exact (mul_le_mul_of_nonneg_left k (sq_nonneg r)).trans_eq (by field_simp [cp.ne',rp.ne'])
  exact ⟨r^2*Lm,Lmroot,dist,actual_fixed_radius_split_response valid rp hh.1 comp⟩


/-- Actual physical flow split jets, with the r^{-4} conversion of
the admitted L-column Lipschitz constant. -/
theorem actual_flow_physical_split_jets {ρ : Radii} {U : Uniform} {φ : ℝ→ℝ}
    {f : Selection} {r : ℝ} (valid : U.valid) (rp : 0<r)
    (flow : flowOK U φ (canonicalDatum ρ) r f) :
    let J := fixedRadiusPhysicalDetuning U r
    (∀ l∈J, HasDerivWithinAt (split f r) (derivWithin (split f r) J l) J l) ∧
    ∀ l∈J,∀ mu∈J, |derivWithin (split f r) J l-derivWithin (split f r) J mu|≤
      (2*U.graphBound/r^4)*|l-mu| := by
  let I := Icc U.Llo U.Lhi
  let J := fixedRadiusPhysicalDetuning U r
  let F := detuningSplit f r
  have ad := IndependentWings.admitted_split_jets flow.1 valid rp valid.2.2.1.le
  have map := fixed_radius_physical_detuning_map U rp
  have col (l : ℝ) (hl : l∈J) : HasDerivWithinAt (split f r)
      (derivWithin F I (l/r^2)/r^2) J l := by
    have e := fixed_radius_physical_detuning_column rp hl (ad.1 (l/r^2) (map hl))
    exact e.congr (fun x _=>by unfold detuningSplit; rw [show r^2*(x/r^2)=x by field_simp [rp.ne']])
      (by unfold detuningSplit; rw [show r^2*(l/r^2)=l by field_simp [rp.ne']])
  have uid : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (mul_lt_mul_of_pos_left valid.2.1 (sq_pos_of_pos rp))
  have eq (l : ℝ) (hl : l∈J) := (col l hl).derivWithin (uid l hl)
  refine ⟨fun l hl=>(eq l hl).symm ▸ col l hl,?_⟩
  intro l hl mu hm
  rw [eq l hl,eq mu hm,←sub_div,abs_div,abs_of_pos (sq_pos_of_pos rp)]
  have b := div_le_div_of_nonneg_right (ad.2 _ (map hl) _ (map hm)) (sq_nonneg r)
  exact b.trans_eq (by rw [←sub_div,abs_div,abs_of_pos (sq_pos_of_pos rp)]; field_simp [rp.ne'])

set_option maxHeartbeats 3200000 in
/-- The fixed-r root coefficient for the same selected pair, after
the true simple roots above have been constructed. This theorem
requires the explicit original window data, and its constants are
at a fixed tableau and fixed radius. It is not a family-uniform
root theorem under the whole StatementA.matched contract. -/
theorem actual_fixed_radius_same_selection_root_expansion {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {r d H E CW : ℝ}
    {S : Wing→ℝ→Plane→ℝ} {V : Wing→Plane→ℝ}
    {a : Wing→ℝ→ℝ→ℝ} {N : Wing→ℝ→ℝ→ℕ}
    (valid : U.valid) (Hp : 0<H) (Ep : 0<E)
    (flowOKdata : flowOK U φ (canonicalDatum ρ) r f)
    (flow : ActualCanonicalFlowWindow U f r CW)
    (limits : ∀ w, ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U f w d r H E (S w) (V w) (a w) (N w)) :
    ∃ lamf,simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lamf ∧
    ∃ Hstar∈Ioc 0 H, ∃ Cr>0,
      let κ := fixedRadiusSplitResponse T U f r V lamf/deriv (split f r) lamf
      ∀ h∈Ioc 0 Hstar, let m := gluedSelection T (canonicalDatum ρ) φ U d r h (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
      ∃ lamm,simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) lamm ∧
        |lamm-lamf-h^2*κ|≤Cr*h^3 := by
  let J := fixedRadiusPhysicalDetuning U r
  let F := split f r
  let R := fixedRadiusSplitResponse T U f r V
  let c := actualFlowCenterLower U/2
  let D := 2*U.graphBound/r^4
  have rp := flow.radius
  have cp : 0<c := by unfold c actualFlowCenterLower; positivity
  have D0 : 0≤D := by unfold D; have := valid.2.2.1; positivity
  obtain ⟨lf,lfroot,H0,H0room,B,Bp,roots⟩ := actual_fixed_radius_same_selection_roots valid Hp Ep flow limits
  have response := (actual_fixed_radius_split_response_family valid rp Hp limits).1
  have uid : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (mul_lt_mul_of_pos_left valid.2.1 (sq_pos_of_pos rp))
  have dc := (contDiffOn_one_iff_derivWithin uid).mp response |>.2
  obtain ⟨M,Mbd⟩ := isCompact_Icc.exists_bound_of_continuousOn dc
  let M0 := |M|+1
  have M0p : 0<M0 := by unfold M0; positivity
  have jets := actual_flow_physical_split_jets valid rp flowOKdata
  have room {A : Selection} {l : ℝ} (root : simple (canonicalDatum ρ) A r CW c l) :
      l∈Ioo (r^2*U.Llo) (r^2*U.Lhi) := by
    have e := root.1.1
    unfold inWindow at e
    rw [show center (canonicalDatum ρ)=0 by simp [canonicalDatum,center],sub_zero] at e
    have h := flow.interior (l/r^2) e
    have lo := (lt_div_iff₀ (sq_pos_of_pos rp)).mp h.1
    have hi := (div_lt_iff₀ (sq_pos_of_pos rp)).mp h.2
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  have lfi := room lfroot
  have lfmem : lf∈J := ⟨lfi.1.le,lfi.2.le⟩
  have Df : derivWithin F J lf=deriv F lf := by
    exact derivWithin_of_mem_nhds (Icc_mem_nhds lfi.1 lfi.2)
  let d0 := deriv F lf
  have d0p : 0<d0 := (mul_pos cp rp).trans_le lfroot.2.1
  let κ := R lf/d0
  let Hstar := min H0 1
  let C := (D*B^2+2*E*r^4+M0*B)/d0
  have Cpos : 0<C := by unfold C; positivity
  refine ⟨lf,lfroot,Hstar,⟨lt_min H0room.1 zero_lt_one,(min_le_left ..).trans H0room.2⟩,C,Cpos,?_⟩
  dsimp only
  intro h hh
  obtain ⟨lm,lmroot,displacement,res⟩ := roots h ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  let m := gluedSelection T (canonicalDatum ρ) φ U d r h (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
  have lmi := room lmroot
  have lmmem : lm∈J := ⟨lmi.1.le,lmi.2.le⟩
  have res0 := (res.error lm lmmem).2.1
  change |split m r lm-F lm+h^2*R lm|≤2*E*h^3*r^4 at res0
  rw [lmroot.1.2,zero_sub,show -F lm+h^2*R lm= -(F lm-h^2*R lm) by ring,abs_neg] at res0
  obtain ⟨ξ,hξ,eq⟩ := IndependentWings.closed_interval_secant jets.1 lfmem lmmem
  have ξmem := (convex_Icc ..).ordConnected.uIcc_subset lfmem lmmem hξ
  have ξgap : |ξ-lf|≤|lm-lf| := by
    rcases le_total lf lm with a|a
    · rw [uIcc_of_le a] at hξ
      rw [abs_of_nonneg (sub_nonneg.mpr hξ.1),abs_of_nonneg (sub_nonneg.mpr a)]
      linarith only [hξ.2]
    · rw [uIcc_of_ge a] at hξ
      rw [abs_of_nonpos (sub_nonpos.mpr hξ.2),abs_of_nonpos (sub_nonpos.mpr a)]
      linarith only [hξ.1]
  have lip := jets.2 ξ ξmem lf lfmem
  change |derivWithin F J ξ-derivWithin F J lf|≤D*|ξ-lf| at lip
  rw [Df] at lip
  change F lm-F lf=derivWithin F J ξ*(lm-lf) at eq
  have zf : F lf=0 := lfroot.1.2
  rw [zf,sub_zero] at eq
  have errorF : |d0*(lm-lf)-F lm|≤D*B^2*h^4 := by
    rw [eq,show d0*(lm-lf)-derivWithin F J ξ*(lm-lf)=
      (d0-derivWithin F J ξ)*(lm-lf) by ring,abs_mul,abs_sub_comm d0]
    have b := lip.trans (mul_le_mul_of_nonneg_left ξgap D0)
    calc
      _≤(D*|lm-lf|)*|lm-lf| := mul_le_mul_of_nonneg_right b (abs_nonneg _)
      _≤(D*(B*h^2))*(B*h^2) := by gcongr
      _=_ := by ring
  have Rdiff : |R lm-R lf|≤M0*|lm-lf| := by
    have b : ‖R lm-R lf‖≤M0*‖lm-lf‖ :=
      (convex_Icc (r^2*U.Llo) (r^2*U.Lhi)).norm_image_sub_le_of_norm_derivWithin_le
        (response.differentiableOn (by decide)) (fun l hl=>by
          have p := Mbd l hl
          exact p.trans (show M≤M0 from by unfold M0; linarith only [le_abs_self M])) lfmem lmmem
    simpa only [Real.norm_eq_abs] using b
  have hh1 := hh.2.trans (min_le_right ..)
  have h43 : h^4≤h^3 := by nlinarith only [mul_le_mul_of_nonneg_left hh1 (pow_nonneg hh.1.le 3)]
  have err : |d0*(lm-lf)-h^2*R lf|≤(D*B^2+2*E*r^4+M0*B)*h^3 := by
    rw [show d0*(lm-lf)-h^2*R lf=(d0*(lm-lf)-F lm)+(F lm-h^2*R lm)+h^2*(R lm-R lf) by ring]
    have a : |(d0*(lm-lf)-F lm)+(F lm-h^2*R lm)+h^2*(R lm-R lf)|≤
      |d0*(lm-lf)-F lm|+|F lm-h^2*R lm|+|h^2*(R lm-R lf)| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
    refine a.trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
    have b := mul_le_mul_of_nonneg_left (Rdiff.trans (mul_le_mul_of_nonneg_left displacement M0p.le)) (sq_nonneg h)
    have k1 := mul_le_mul_of_nonneg_left h43 (mul_nonneg D0 (sq_nonneg B))
    have k2 := mul_le_mul_of_nonneg_left h43 (mul_nonneg M0p.le Bp.le)
    nlinarith only [errorF,res0,b,k1,k2]
  refine ⟨lm,lmroot,?_⟩
  change |lm-lf-h^2*κ|≤C*h^3
  have eqκ : d0*(lm-lf-h^2*κ)=d0*(lm-lf)-h^2*R lf := by unfold κ; field_simp [d0p.ne']
  rw [←eqκ,abs_mul,abs_of_pos d0p] at err
  unfold C
  rw [show (D*B^2+2*E*r^4+M0*B)/d0*h^3=(D*B^2+2*E*r^4+M0*B)*h^3/d0 by ring]
  apply (le_div_iff₀ d0p).mpr
  rw [mul_comm]
  exact err


/-- Radius-uniform bound on the actual coefficient from the preceding
root expansion, when the R33 common envelope and actual root
window are retained. In the canonical datum the leading
StatementA coefficient is zero. The fixed-r step error constant
does not occur here. -/
theorem actual_fixed_radius_root_coefficient_radius_bounds {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {r CW lamf C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    {V : Wing→Plane→ℝ} {b : Rates}
    (flow : ActualCanonicalFlowWindow U f r CW)
    (root : simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U/2) lamf)
    (bounds : ∀ w, RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax Couter b (fixedRadiusStoppedAnchor T U f w r (V w))) :
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Claunch := (1+Kmesh*U.δ)*Couter
    let Cval := retainedCenterValueBudget U B b
    let Cq := retainedCenterQuadratureBudget U K C b
    let shield := retainedCenterShield U b r
    |fixedRadiusSplitResponse T U f r V lamf/deriv (split f r) lamf|≤
      (4*r^3/actualFlowCenterLower U)*((Cval*(2+CW)+2*Γ*Cq)*r^2+shield*(Mv+Qmax+Claunch+Γ*U.δ/2)) := by
  let c := actualFlowCenterLower U
  have cp : 0<c := by unfold c actualFlowCenterLower; positivity
  have rp := flow.radius
  have win : |lamf/r^2|≤CW*r := by
    have h := root.1.1
    unfold inWindow at h
    rwa [show center (canonicalDatum ρ)=0 by simp [canonicalDatum,center],sub_zero] at h
  have room := flow.interior (lamf/r^2) win
  have A := actual_fixed_radius_split_response_radius_bounds rp bounds (lamf/r^2)
    ⟨room.1.le,room.2.le⟩ CW flow.width.le win
  rw [show r^2*(lamf/r^2)=lamf by field_simp [rp.ne']] at A
  have d0 : 0<(c/2)*r := by positivity
  have dp : 0<deriv (split f r) lamf := d0.trans_le root.2.1
  dsimp only
  rw [abs_div,abs_of_pos dp]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) d0 root.2.1).trans
    ((div_le_div_of_nonneg_right A d0.le).trans_eq (by unfold c at cp ⊢; field_simp [cp.ne',rp.ne']; ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
