module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusAnchorBounds
import all RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.NumericRootCapture

/-! R39. The true two-wing splitting response in physical lambda,
obtained from the same selected center functions. The common
height shift cancels exactly. No root or equality of centers is
a premise of this readback. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The exact physical response interval, lambda=r² L. -/
def fixedRadiusPhysicalDetuning (U : Uniform) (r : ℝ) : Set ℝ :=
  Icc (r^2*U.Llo) (r^2*U.Lhi)

theorem fixed_radius_physical_detuning_map (U : Uniform) {r : ℝ} (rp : 0<r) :
    MapsTo (fun lam : ℝ=>lam/r^2) (fixedRadiusPhysicalDetuning U r) (Icc U.Llo U.Lhi) := by
  intro l hl
  exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [hl.1]),
    (div_le_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [hl.2])⟩

theorem fixed_radius_physical_detuning_column {U : Uniform} {r l D : ℝ} {F : ℝ→ℝ}
    (rp : 0<r) (_hl : l∈fixedRadiusPhysicalDetuning U r)
    (reg : HasDerivWithinAt F D (Icc U.Llo U.Lhi) (l/r^2)) :
    HasDerivWithinAt (fun lam=>F (lam/r^2)) (D/r^2) (fixedRadiusPhysicalDetuning U r) l := by
  have a := reg.comp l (((hasDerivAt_id' l).div_const (r^2)).hasDerivWithinAt)
    (fixed_radius_physical_detuning_map U rp)
  simpa only [Function.comp_def,mul_one_div] using a

/-- The literal physical splitting response coefficient of the same
two continuous stopped anchors, with the sign of the frozen paper. -/
def fixedRadiusSplitResponse {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (r : ℝ) (V : Wing→Plane→ℝ) (lam : ℝ) : ℝ :=
  -r^4*(fixedRadiusStoppedAnchor T U f .repelling r (V .repelling) (lam/r^2)-
    fixedRadiusStoppedAnchor T U f .attracting r (V .attracting) (lam/r^2))

/-- The original numerical pasted selection, not a new pair of
center functions. Its common q_theta shift disappears from the
actual physical split. -/
theorem same_completed_center_split_identity {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection}
    {r h d : ℝ} (rp : 0<r) (hp : 0<h)
    (S : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) (L : ℝ) :
    let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
    let cn := fun w=>normalizedHermiteCenter T f w r h
      (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
    detuningSplit m r L-detuningSplit f r L=h^2*r^4*(cn .repelling L-cn .attracting L) := by
  dsimp only
  rw [detuningSplit_read rp,detuningSplit_read rp]
  unfold normalizedHermiteCenter
  change sameGluedGraph (ρ:=ρ) T φ U .repelling d r h (S .repelling) (a .repelling) (N .repelling) 0 L-
    sameGluedGraph (ρ:=ρ) T φ U .attracting d r h (S .attracting) (a .attracting) (N .attracting) 0 L-
      (f.u .repelling 0 L-f.u .attracting 0 L)=_
  field_simp [rp.ne',hp.ne']
  ring

theorem fixed_radius_split_response_error_identity {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {r h d : ℝ} (rp : 0<r) (hp : 0<h)
    (S V : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) :
    let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
    let cn := fun w=>normalizedHermiteCenter T f w r h
      (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
    let χ := fun w=>fixedRadiusStoppedAnchor T U f w r (V w)
    (fun lam=>split m r lam-split f r lam+h^2*fixedRadiusSplitResponse T U f r V lam)=
      fun lam=>h^2*r^4*((cn .repelling (lam/r^2)-χ .repelling (lam/r^2))-
        (cn .attracting (lam/r^2)-χ .attracting (lam/r^2))) := by
  let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
  let cn := fun w=>normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0)
  let χ := fun w=>fixedRadiusStoppedAnchor T U f w r (V w)
  funext lam
  have eq := same_completed_center_split_identity (ρ:=ρ) (T:=T) (φ:=φ) (U:=U) (f:=f)
    (d:=d) rp hp S a N (lam/r^2)
  change detuningSplit m r (lam/r^2)-detuningSplit f r (lam/r^2)=_ at eq
  unfold detuningSplit at eq
  rw [show r^2*(lam/r^2)=lam by field_simp [rp.ne']] at eq
  change split m r lam-split f r lam+h^2*fixedRadiusSplitResponse T U f r V lam=_
  rw [eq]
  unfold fixedRadiusSplitResponse
  change h^2*r^4*(cn .repelling (lam/r^2)-cn .attracting (lam/r^2))+
    h^2*(-r^4*(χ .repelling (lam/r^2)-χ .attracting (lam/r^2)))=_
  ring

/-- C¹_lambda expansion of the physical split on the full admitted
response interval. The h³*r⁴ value and h³*r² derivative weights
are kept separately. This is a response, not a root assertion. -/
structure ActualFixedRadiusSplitResponse {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (f : Selection) (d r h E : ℝ)
    (S V : Wing→Plane→ℝ) (a : Wing→ℝ→ℝ) (N : Wing→ℝ→ℕ) : Prop where
  regular : ContDiffOn ℝ 1 (fixedRadiusSplitResponse T U f r V) (fixedRadiusPhysicalDetuning U r)
  numeric : ContDiffOn ℝ 2 (split (gluedSelection T (canonicalDatum ρ) φ U d r h S a N) r)
    (fixedRadiusPhysicalDetuning U r)
  error :
    let J := fixedRadiusPhysicalDetuning U r
    let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
    let R := fun lam=>split m r lam-split f r lam+h^2*fixedRadiusSplitResponse T U f r V lam
    ∀ lam∈J, HasDerivWithinAt R (derivWithin R J lam) J lam ∧
      |R lam|≤2*E*h^3*r^4 ∧ |derivWithin R J lam|≤2*E*h^3*r^2

set_option maxHeartbeats 2200000 in
theorem actual_fixed_radius_split_response {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {r h d E : ℝ}
    {S V : Wing→Plane→ℝ} {a : Wing→ℝ→ℝ} {N : Wing→ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h)
    (data : ∀ w, ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U f w d r h E (S w) (V w) (a w) (N w)) :
    ActualFixedRadiusSplitResponse (ρ:=ρ) T φ U f d r h E S V a N := by
  let I := Icc U.Llo U.Lhi
  let J := fixedRadiusPhysicalDetuning U r
  let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
  let χ := fun w=>fixedRadiusStoppedAnchor T U f w r (V w)
  let y := fun w=>sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) 0
  let cn := fun w=>normalizedHermiteCenter T f w r h (y w)
  let l := fun lam : ℝ=>lam/r^2
  let v := fun L=> (cn .repelling L-χ .repelling L)-(cn .attracting L-χ .attracting L)
  let R := fun lam=>split m r lam-split f r lam+h^2*fixedRadiusSplitResponse T U f r V lam
  have map := fixed_radius_physical_detuning_map U rp
  have lr : ContDiff ℝ 2 l := by unfold l; fun_prop
  have regχ (w : Wing) : ContDiffOn ℝ 1 (χ w ∘ l) J :=
    (data w).coefficient.comp ((lr.of_le (by decide)).contDiffOn) map
  have regY (w : Wing) : ContDiffOn ℝ 2 (y w ∘ l) J :=
    (data w).physical.comp lr.contDiffOn map
  have rr : ContDiffOn ℝ 1 (fixedRadiusSplitResponse T U f r V) J :=
    contDiffOn_const.mul ((regχ .repelling).sub (regχ .attracting))
  have nm : ContDiffOn ℝ 2 (split m r) J := (regY .repelling).sub (regY .attracting)
  refine ⟨rr,nm,?_⟩
  dsimp only
  intro lam hl
  let L := lam/r^2
  have Lh : L∈I := map hl
  have eq : R=(fun x=>h^2*r^4*v (x/r^2)) :=
    fixed_radius_split_response_error_identity rp hp S V a N
  have vder : HasDerivWithinAt v
    ((derivWithin (cn .repelling) I L-derivWithin (χ .repelling) I L)-
      (derivWithin (cn .attracting) I L-derivWithin (χ .attracting) I L)) I L := by
    have a (w : Wing) : HasDerivWithinAt (cn w) (derivWithin (cn w) I L) I L :=
      (((data w).normalized.differentiableOn (by decide)) L Lh).hasDerivWithinAt
    have b (w : Wing) : HasDerivWithinAt (χ w) (derivWithin (χ w) I L) I L :=
      (((data w).coefficient.differentiableOn (by decide)) L Lh).hasDerivWithinAt
    exact ((a .repelling).sub (b .repelling)).sub ((a .attracting).sub (b .attracting))
  have dv := (fixed_radius_physical_detuning_column rp hl vder).const_mul (h^2*r^4)
  rw [←eq] at dv
  have uid : UniqueDiffWithinAt ℝ J lam :=
    uniqueDiffOn_Icc (mul_lt_mul_of_pos_left valid.2.1 (sq_pos_of_pos rp)) lam hl
  have val (w : Wing) := (data w).bound L Lh
  have vb : |v L|≤2*E*h := (abs_sub ..).trans (by linarith only [(val .repelling).1,(val .attracting).1])
  have db : |(derivWithin (cn .repelling) I L-derivWithin (χ .repelling) I L)-
      (derivWithin (cn .attracting) I L-derivWithin (χ .attracting) I L)|≤2*E*h :=
    (abs_sub ..).trans (by linarith only [(val .repelling).2,(val .attracting).2])
  change HasDerivWithinAt R (derivWithin R J lam) J lam ∧ |R lam|≤_ ∧ |derivWithin R J lam|≤_
  refine ⟨dv.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤h^2*r^4)]
    exact (mul_le_mul_of_nonneg_left vb (by positivity)).trans_eq (by ring)
  · rw [dv.derivWithin uid,abs_mul,abs_of_nonneg (by positivity : 0≤h^2*r^4),abs_div,abs_of_pos (sq_pos_of_pos rp)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right db (sq_nonneg r)) (by positivity)).trans_eq
      (by field_simp [rp.ne'])


/-- Same h-independent response for both wings and the entire
positive-step family. Both local center selections are arguments
of the literal gluedSelection. -/
theorem actual_fixed_radius_split_response_family {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {r d H E : ℝ}
    {S : Wing→ℝ→Plane→ℝ} {V : Wing→Plane→ℝ}
    {a : Wing→ℝ→ℝ→ℝ} {N : Wing→ℝ→ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (Hp : 0<H)
    (limits : ∀ w, ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U f w d r H E (S w) (V w) (a w) (N w)) :
    ContDiffOn ℝ 1 (fixedRadiusSplitResponse T U f r V) (fixedRadiusPhysicalDetuning U r) ∧
    ∀ h∈Ioc 0 H, ActualFixedRadiusSplitResponse (ρ:=ρ) T φ U f d r h E
      (fun w=>S w h) V (fun w=>a w h) (fun w=>N w h) := by
  have steps (h : ℝ) (hh : h∈Ioc 0 H) :=
    actual_fixed_radius_split_response valid rp hh.1 (fun w=>(limits w).2.1 h hh)
  exact ⟨(steps H ⟨Hp,le_rfl⟩).regular,steps⟩

/-- Exact radius-uniform value envelope of the physical response
coefficient. The common shift cancels and the R33 finite shield
remains; no R34--R38 fixed-radius constant occurs in this bound. -/
theorem actual_fixed_radius_split_response_radius_bounds {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {r C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    {V : Wing→Plane→ℝ} {b : Rates}
    (rp : 0<r)
    (bounds : ∀ w, RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax Couter b (fixedRadiusStoppedAnchor T U f w r (V w))) :
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Claunch := (1+Kmesh*U.δ)*Couter
    let Cval := retainedCenterValueBudget U B b
    let Cq := retainedCenterQuadratureBudget U K C b
    let shield := retainedCenterShield U b r
    ∀ L∈Icc U.Llo U.Lhi,∀ CW≥0, |L|≤CW*r →
      |fixedRadiusSplitResponse T U f r V (r^2*L)|≤
        2*r^4*((Cval*(2+CW)+2*Γ*Cq)*r^2+shield*(Mv+Qmax+Claunch+Γ*U.δ/2)) := by
  dsimp only
  intro L hl CW CW0 win
  unfold fixedRadiusSplitResponse
  rw [show r^2*L/r^2=L by field_simp [rp.ne'],abs_mul,abs_neg,abs_of_nonneg (pow_nonneg rp.le 4)]
  have a := (bounds .repelling L hl).2 CW CW0 win
  have b := (bounds .attracting L hl).2 CW CW0 win
  calc
    _≤r^4*(|fixedRadiusStoppedAnchor T U f .repelling r (V .repelling) L|+
      |fixedRadiusStoppedAnchor T U f .attracting r (V .attracting) L|) :=
      mul_le_mul_of_nonneg_left (abs_sub ..) (pow_nonneg rp.le 4)
    _≤_ := by
      have z := mul_le_mul_of_nonneg_left (add_le_add a b) (pow_nonneg rp.le 4)
      convert z using 1; ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
