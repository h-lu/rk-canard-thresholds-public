module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMatchedRoots
public import RKPilot.GeneralTableau.DotActualUniformCenter
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Physical ParallelWeightedTransport NumericRoot FlowLimit A06 FoldResidual BridgeDetuning MatchedCollar NumericRoot.Sharp
noncomputable section

/-- The value germ in the retained readback is necessary: a displayed
`derivWithin` value alone would not imply the center is differentiable. -/
theorem actual_center_derivative_from_hermite_readback
    {A : RetainedHermiteMotion} {I : Set ℝ} {L H : ℝ} {cn : ℝ → ℝ}
    (hL : L ∈ I) (w : HermiteCenterReadback A I L H cn) :
    HasDerivWithinAt (fun l => A.e 0 l/H^2)
      (derivWithin (A.e 0) I L/H^2) I L :=
  w.column.congr_of_eventuallyEq_of_mem w.germ hL

/-- A uniform error budget transfers the actual flow sign bracket to
the actual numerical split. The numerical slope assumption is exposed,
not obtained by differentiating an inequality between values. -/
theorem actual_canonical_window_capture_of_uniform_bounds
    {ρ : Radii} {U : Uniform} {f m : Selection} {r h CW Q R H : ℝ}
    (valid : U.valid) (flow : ActualCanonicalFlowWindow U f r CW)
    (hh : 0 < h) (hr : r ≤ R) (hH : h ≤ H) (hQ : 0 ≤ Q)
    (room : Q*H^2*R^2 < actualFlowCenterLower U*CW-15/U.δ^2)
    (error : ∀ L, |L| ≤ CW*r →
        |detuningSplit m r L-detuningSplit f r L| ≤ Q*h^2*r^6)
    (slope : ∀ L ∈ Icc U.Llo U.Lhi,
      HasDerivWithinAt (detuningSplit m r)
        (derivWithin (detuningSplit m r) (Icc U.Llo U.Lhi) L)
        (Icc U.Llo U.Lhi) L ∧
      (actualFlowCenterLower U/2)*r^3 ≤
        derivWithin (detuningSplit m r) (Icc U.Llo U.Lhi) L) :
    ∃ L ∈ Icc (-CW*r) (CW*r), detuningSplit m r L = 0 ∧
      simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) (r^2*L) := by
  have hp := flow.radius
  have hw := mul_pos flow.width hp
  have hs : 0 ≤ H+h := by linarith only [hh,hH]
  have rs : 0 ≤ R+r := by linarith only [hp,hr]
  have qh : h^2 ≤ H^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hH) hs]
  have qr : r^2 ≤ R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) rs]
  have q := mul_le_mul_of_nonneg_left
    (mul_le_mul qh qr (sq_nonneg r) (sq_nonneg H)) hQ
  have q' : Q*h^2*r^2 ≤ Q*H^2*R^2 := by simpa only [mul_assoc] using q
  have small := mul_lt_mul_of_pos_right (q'.trans_lt room) (pow_pos hp 4)
  have el := (abs_le.mp (error (-CW*r) (by rw [neg_mul,abs_neg,abs_of_pos hw]))).2
  have er := (abs_le.mp (error (CW*r) (by rw [abs_of_pos hw]))).1
  obtain ⟨left,right⟩ := actual_canonical_flow_window_bracket flow
  have ml : detuningSplit m r (-CW*r) < 0 := by nlinarith only [small,left,el]
  have mr : 0 < detuningSplit m r (CW*r) := by nlinarith only [small,right,er]
  have cp : 0 < actualFlowCenterLower U/2 := by unfold actualFlowCenterLower; positivity
  exact actual_canonical_simple_root_from_bracket (ρ:=ρ) valid hp cp flow.width
    flow.interior ml mr slope

/-- Canonical roots for the actual glued selection, uniformly over an
independent rectangle whenever the two actual Hermite center germs and
their uniform budgets are provided there. The numerical root and
numerical split slope are not assumptions. -/
theorem actual_glued_canonical_window_capture_of_centers
    {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ → ℝ}
    {U : Uniform} {f : Selection} {d r h CW B R H : ℝ}
    (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ)
    (valid : U.valid) (flow : ActualCanonicalFlowWindow U f r CW)
    (hh : 0 < h) (hr : r ≤ R) (hH : h ≤ H) (hB : 0 ≤ B)
    (room : (2*B)*H^2*R^2 < actualFlowCenterLower U*CW-15/U.δ^2)
    (roomDeriv : (2*B)*H^2*R^2 ≤ actualFlowCenterLower U/2) :
    let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
    let cn := fun w => normalizedHermiteCenter T f w r h
      (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
    (∀ w L, L ∈ Icc U.Llo U.Lhi →
        HasDerivWithinAt (cn w) (derivWithin (cn w) (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L) →
    (∀ w L, L ∈ Icc U.Llo U.Lhi →
        |derivWithin (cn w) (Icc U.Llo U.Lhi) L| ≤ B*r ∧
          (|L| ≤ CW*r → |cn w L| ≤ B*r^2)) →
    ∃ L ∈ Icc (-CW*r) (CW*r), detuningSplit m r L = 0 ∧
      simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) (r^2*L) := by
  intro m cn centerDeriv bounds
  let I := Icc U.Llo U.Lhi
  let F := detuningSplit f r
  let G := detuningSplit m r
  have hp := flow.radius
  have eq (L : ℝ) : G L=F L+h^2*r^4*(cn .repelling L-cn .attracting L) := by
    have e := same_completed_center_split_identity (ρ:=ρ) (T:=T) (φ:=φ)
      (U:=U) (f:=f) (d:=d) hp hh S a N L
    change G L-F L=h^2*r^4*(cn .repelling L-cn .attracting L) at e
    linarith only [e]
  have hnon : 0 ≤ h^2*r^4 := by positivity
  have qh : h^2 ≤ H^2 := by
    have hs : 0 ≤ H+h := by linarith only [hh,hH]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) hs]
  have qr : r^2 ≤ R^2 := by
    have rs : 0 ≤ R+r := by linarith only [hp,hr]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) rs]
  have smallD : (2*B)*h^2*r^2≤actualFlowCenterLower U/2 := by
    have le := mul_le_mul_of_nonneg_left
      (mul_le_mul qh qr (sq_nonneg r) (sq_nonneg H)) (show 0≤2*B by positivity)
    exact (show (2*B)*h^2*r^2≤(2*B)*H^2*R^2 by simpa only [mul_assoc] using le).trans roomDeriv
  apply actual_canonical_window_capture_of_uniform_bounds (ρ:=ρ) valid flow hh hr hH
    (show 0≤2*B by positivity) room
  · intro L wL
    have l := flow.interior L wL
    have lI : L ∈ I := ⟨l.1.le,l.2.le⟩
    change |G L-F L|≤(2*B)*h^2*r^6
    rw [eq,add_sub_cancel_left,abs_mul,abs_of_nonneg hnon]
    have e := (abs_sub (cn .repelling L) (cn .attracting L)).trans
      (add_le_add ((bounds .repelling L lI).2 wL) ((bounds .attracting L lI).2 wL))
    exact (mul_le_mul_of_nonneg_left e hnon).trans_eq (by ring)
  · intro L lI
    have der (w : Wing) : HasDerivWithinAt (cn w) (derivWithin (cn w) I L) I L := by
      exact centerDeriv w L lI
    have e := (flow.slope L lI).1.add (((der .repelling).sub (der .attracting)).const_mul (h^2*r^4))
    change HasDerivWithinAt (fun l=>F l+h^2*r^4*(cn .repelling l-cn .attracting l))
      (derivWithin F I L+h^2*r^4*(derivWithin (cn .repelling) I L-derivWithin (cn .attracting) I L)) I L at e
    rw [←funext eq] at e
    have read := e.derivWithin (uniqueDiffOn_Icc valid.2.1 L lI)
    refine ⟨read.symm ▸ e, ?_⟩
    change (actualFlowCenterLower U/2)*r^3≤derivWithin G I L
    rw [read]
    have db := (abs_sub (derivWithin (cn .repelling) I L) (derivWithin (cn .attracting) I L)).trans
      (add_le_add (bounds .repelling L lI).1 (bounds .attracting L lI).1)
    have low := mul_le_mul_of_nonneg_left (abs_le.mp db).1 hnon
    nlinarith only [(flow.slope L lI).2,low,
      mul_le_mul_of_nonneg_right smallD (pow_nonneg hp.le 3)]

/-- Recover the germ formulation without requiring access to any selected
derivative outside the retained chart. -/
theorem actual_glued_canonical_window_capture
    {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ → ℝ}
    {U : Uniform} {f : Selection} {d r h CW B R H : ℝ}
    (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ)
    (valid : U.valid) (flow : ActualCanonicalFlowWindow U f r CW)
    (hh : 0 < h) (hr : r ≤ R) (hH : h ≤ H) (hB : 0 ≤ B)
    (room : (2*B)*H^2*R^2 < actualFlowCenterLower U*CW-15/U.δ^2)
    (roomDeriv : (2*B)*H^2*R^2 ≤ actualFlowCenterLower U/2) :
    let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
    let cn := fun w => normalizedHermiteCenter T f w r h
      (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
    (∀ w L, L ∈ Icc U.Llo U.Lhi →
        ∃ A, HermiteCenterReadback A (Icc U.Llo U.Lhi) L (h*r) (cn w)) →
    (∀ w L, L ∈ Icc U.Llo U.Lhi →
        |derivWithin (cn w) (Icc U.Llo U.Lhi) L| ≤ B*r ∧
          (|L| ≤ CW*r → |cn w L| ≤ B*r^2)) →
    ∃ L ∈ Icc (-CW*r) (CW*r), detuningSplit m r L = 0 ∧
      simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) (r^2*L) := by
  intro m cn germs bounds
  apply actual_glued_canonical_window_capture_of_centers (ρ:=ρ) S a N
    valid flow hh hr hH hB room roomDeriv
  · intro w L lI
    obtain ⟨A,g⟩ := germs w L lI
    exact (g.column.derivWithin (uniqueDiffOn_Icc valid.2.1 L lI)).symm ▸ g.column
  · exact bounds

/-- The actual R39 criterion supplies the differentiability and both
center bounds used in the canonical root argument. The independent
radius/step rectangle is selected before the tableau and all graphs. -/
theorem actual_glued_uniform_root_from_retained_criterion
    {U : Uniform} (valid : U.valid) (b : Rates)
    (C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW : ℝ)
    (CWp : 0 < CW) (margin : 0 < actualFlowCenterLower U*CW-15/U.δ^2) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ),
      ∀ {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ → ℝ}
        {f : Selection} {d r h : ℝ},
        r ≤ R → 0 < h → h ≤ H → ActualCanonicalFlowWindow U f r CW →
        ∀ (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ),
        (∀ w, SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U w
          d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter b
          f (S w) (a w) (N w)) →
        let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
        ∃ L ∈ Icc (-CW*r) (CW*r), detuningSplit m r L = 0 ∧
          simple (canonicalDatum ρ) m r CW (actualFlowCenterLower U/2) (r^2*L) := by
  obtain ⟨Q,hQ,env⟩ := retained_center_radius_bounds_absorbed U b valid.1
    C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter CW CWp.le
  let μ := actualFlowCenterLower U*CW-15/U.δ^2
  let c := actualFlowCenterLower U
  have cpos : 0 < c := by unfold c actualFlowCenterLower; positivity
  let R := min 1 (min (μ/(4*Q)) (c/(4*Q)))
  have μpos : 0 < μ := margin
  have Rpos : 0 < R := by unfold R; positivity
  have R1 : R ≤ 1 := min_le_left .. 
  have Rsq : R^2 ≤ R := by nlinarith only [mul_nonneg Rpos.le (sub_nonneg.mpr R1)]
  have h4Q : 0 < 4*Q := by positivity
  have Ra : R ≤ μ/(4*Q) := (min_le_right ..).trans (min_le_left ..)
  have Rb : R ≤ c/(4*Q) := (min_le_right ..).trans (min_le_right ..)
  have Rμ := (le_div_iff₀ h4Q).mp Ra
  have Rc := (le_div_iff₀ h4Q).mp Rb
  have Qsq := mul_le_mul_of_nonneg_left Rsq (show 0 ≤ 2*Q by positivity)
  have mval : (2*Q)*1^2*R^2 < μ := by nlinarith only [Rμ,Qsq,μpos]
  have mder : (2*Q)*1^2*R^2 ≤ c/2 := by nlinarith only [Rc,Qsq]
  refine ⟨R,Rpos,1,zero_lt_one,?_⟩
  intro ρ n T φ f d r h hr hh h1 flow S a N crit
  let cn := fun w => normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
  have raw (w : Wing) : RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax Couter b (cn w) := fun L hl => (crit w L hl).2
  exact actual_glued_canonical_window_capture_of_centers (ρ:=ρ) S a N
    valid flow hh hr h1 hQ.le mval mder
    (fun w L hl => (crit w L hl).1)
    (fun w L hl => env r flow.radius (hr.trans R1) (cn w) (raw w) L hl)
