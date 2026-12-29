module
public import RKPilot.GeneralTableau.MatchedCommonBridgeNormalIncrement
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.InnerProjectionJet

/-! The continued physical RK branch in the same original
stage ball, throughout the collar and inner tube. No exterior
completion is applied during the bridge crossing. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem canonical_bridge_gamma {ρ : Radii} {φ : ℝ→ℝ} {δ x L : ℝ}
    (curve : ∀ t, |t|≤3*δ → φ t=t^2) (hx : |x|<3*δ) (nz : x≠0) :
    collarGamma (canonicalDatum ρ) φ (x,L)= -(1/2) := by
  have der := (canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ) (δ:=δ)
    (fun t ht=>by rw [canonical_parts]; change t^2-φ t=0; rw [curve t ht]; ring) hx).2.1
  have a : deriv (fun ε=> (parts (canonicalDatum ρ) ε 0 (x,φ x)).1) 0=0 := by
    simp_rw [canonical_parts]; simp
  have b : deriv (fun l=> (parts (canonicalDatum ρ) 0 l (x,φ x)).1) 0=0 := by
    simp_rw [canonical_parts]; simp
  have c : deriv (fun y=> (parts (canonicalDatum ρ) 0 0 (x,y)).1) (φ x) = -1 := by
    simp_rw [canonical_parts]
    exact ((hasDerivAt_id (φ x)).const_sub (x^2)).deriv
  unfold collarGamma
  dsimp only
  rw [a,b,c,der,canonical_parts]
  dsimp only
  field_simp
  ring

/-- Actual continued branch and divided output readback on the
physical input, independently of the chosen collar completion. -/
theorem canonical_bridge_scaled_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {w : Wing} {d ν h Bt Ks Kphy : ℝ} {p : State}
    (νp : 0<ν) (h0 : 0≤h) (dp : 0<d) (Bt1 : 1≤Bt) (Ks1 : 1≤Ks) (Kphy1 : 1≤Kphy)
    (room : ‖chartInput φ ν p.2 p.1‖≤d/2) (νroom : ν≤d/8)
    (curve : φ p.1.1=p.1.1^2)
    (outcurve : ∀ x, |x-p.1.1|≤ν*h*Bt*Ks → φ x=x^2)
    (small : h*Bt*Ks≤1/4) (smallPhy : h*Bt*Kphy≤1/2) (stayPhy : h*Bt*Kphy≤d/4)
    (row : A06.RowBound (oriented T w).1 Bt) (wt : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (bound : ∀ u, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤Ks)
    (lip : ∀ u v, ‖u‖≤1 → ‖v‖≤1 → ‖scaledStageRate ν p u-scaledStageRate ν p v‖≤Ks*‖u-v‖)
    (pb : ∀ q : Plane, ‖q‖≤d → ‖vector (canonicalDatum ρ) ν (ν*p.1.2) q‖≤Kphy)
    (pl : ∀ q s : Plane, ‖q‖≤d → ‖s‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*p.1.2) q-vector (canonicalDatum ρ) ν (ν*p.1.2) s‖≤Kphy*‖q-s‖) :
    let q := chartInput φ ν p.2 p.1
    let y := advance T (canonicalDatum ρ) d ν h p.1.2 w q
    (∀ dest, branch (oriented T w) (vector (canonicalDatum ρ) ν (ν*p.1.2)) (ball 0 d) w.sign h q dest ↔ dest=y) ∧
    dividedEndpoint φ ν p.1 y=scaledDividedMap (oriented T w) ν (w.sign*h) p := by
  let q := chartInput φ ν p.2 p.1
  let y := advance T (canonicalDatum ρ) d ν h p.1.2 w q
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have ht : |w.sign*h|≤h := by rw [abs_mul,sg,one_mul,abs_of_nonneg h0]
  obtain ⟨s⟩ := stage_path (oriented T w) (vector (canonicalDatum ρ) ν (ν*p.1.2))
    dp h0 Bt1 Kphy1 row smallPhy stayPhy pb pl q room
  have read := scaled_stage_original_branch (T:=T) (w:=w) νp h0 dp Ks1 Bt1 (zero_le_one.trans Kphy1)
    (room.trans (by linarith)) νroom curve outcurve small smallPhy row wt bound lip pl
  have eq : y=s.out (w.sign*h) := by
    unfold y advance StagePath.out
    rw [boxStages_path s ht]
  exact ⟨fun dest=> (s.branch_iff sg h0 le_rfl dest).trans (by change dest=s.out (w.sign*h) ↔ dest=y; rw [eq]),read.1⟩

/-- Canonical physical input drift from the literal scaled
stage output. It applies to the entire collar as well as the
inner tube; v is the divided height, near -1/2. -/
theorem canonical_scaled_bridge_drift {n : ℕ} {T : Table n} {ν h Bt K : ℝ} {p : State} {w : Wing}
    (ν0 : 0≤ν) (h0 : 0≤h)
    (center : |p.2+1/2|≤1/64) (small : h*(Bt*K)^2≤1/16)
    (euler : ‖scaledStageOutput T ν (w.sign*h) p-(w.sign*h) • scaledStageRate ν p 0‖≤(h*Bt*K)^2) :
    let y := scaledDividedMap T ν (w.sign*h) p
    outward w*(p.1.1-y.1.1)∈Icc (h*ν/8) (3*(h*ν)) := by
  let u := scaledStageOutput T ν (w.sign*h) p
  let y := scaledDividedMap T ν (w.sign*h) p
  have b := (norm_fst_le (u-(w.sign*h) • scaledStageRate ν p 0)).trans euler
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have sq : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  have v : |w.sign*u.1-h*(-p.2)|≤(h*Bt*K)^2 := by
    have eq0 : (u-(w.sign*h) • scaledStageRate ν p 0).1=u.1-(w.sign*h)*(-p.2) := by
      simp [scaledStageRate,smul_eq_mul]
    rw [eq0,Real.norm_eq_abs] at b
    have eq : w.sign*(u.1-(w.sign*h)*(-p.2))=w.sign*u.1-h*(-p.2) := by
      nlinarith only [congrArg (fun x : ℝ=>x*(h*p.2)) sq]
    rw [←eq,abs_mul,sg,one_mul]
    exact b
  have e : |w.sign*u.1-h*(-p.2)|≤h/16 := v.trans (by nlinarith only [mul_le_mul_of_nonneg_right small h0])
  have drift : outward w*(p.1.1-y.1.1)=ν*(w.sign*u.1) := by
    cases w <;> dsimp [y,scaledDividedMap,u,outward,Wing.sign] <;> ring
  change outward w*(p.1.1-y.1.1)∈Icc _ _
  rw [drift]
  have lo := (abs_le.mp e).1
  have hi := (abs_le.mp e).2
  have cen := abs_le.mp center
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left lo ν0,mul_le_mul_of_nonneg_left cen.2 (mul_nonneg ν0 h0),mul_nonneg ν0 h0],
    by nlinarith only [mul_le_mul_of_nonneg_left hi ν0,mul_le_mul_of_nonneg_left cen.1 (mul_nonneg ν0 h0),mul_nonneg ν0 h0]⟩

/-- Normal retention is controlled by the centered value, not
by a crude O(h²) normal error independent of ν and x. -/
theorem canonical_scaled_bridge_damping {n : ℕ} {T : Table n} {ν h C W : ℝ} {p : State} {w : Wing}
    (ν0 : 0≤ν) (h0 : 0≤h) (h1 : h≤1) (C0 : 0≤C) (_W0 : 0≤W)
    (pos : 0<outward w*p.1.1) (small : 2*h*(outward w*p.1.1)≤1)
    (cap : C*h≤1) (width : |p.1.2|≤W)
    (rem : |(scaledDividedMap T ν (w.sign*h) p).2-p.2-(w.sign*h)*bridgeNormalRate ν p|≤
      C*h^2*(|p.1.1| *|p.2+1/2|+ν)) :
    |(scaledDividedMap T ν (w.sign*h) p).2+1/2|≤
      (1-h*(outward w*p.1.1)/4)*|p.2+1/2|+(W+C)*h*ν := by
  let u := outward w*p.1.1
  let e := p.2+1/2
  let y := (scaledDividedMap T ν (w.sign*h) p).2
  have xu : |p.1.1|=u := by
    have sg : |outward w|=1 := by cases w <;> norm_num [outward]
    calc _=|outward w*p.1.1| := by rw [abs_mul,sg,one_mul]
      _=u := abs_of_pos pos
  let z := y-p.2-(w.sign*h)*bridgeNormalRate ν p
  have r : |z|≤C*h^2*(u*|e|+ν) := by simpa only [z,y,e,xu] using rem
  have eq : y+1/2=(1-2*h*u)*e-(w.sign*h)*ν*p.1.2+z := by
    dsimp [z,u,e,y,bridgeNormalRate]
    cases w <;> dsimp [Wing.sign,outward] <;> ring
  rw [eq]
  have d : |(w.sign*h)*ν*p.1.2|≤h*ν*W := by
    rw [abs_mul,abs_mul,abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],
      one_mul,abs_of_nonneg h0,abs_of_nonneg ν0]
    exact mul_le_mul_of_nonneg_left width (by positivity)
  have bd : |(1-2*h*u)*e-(w.sign*h)*ν*p.1.2+z|≤(1-2*h*u)*|e|+h*ν*W+C*h^2*(u*|e|+ν) := by
    have c : |(1-2*h*u)*e|=(1-2*h*u)*|e| := by rw [abs_mul,abs_of_nonneg (by dsimp [u]; linarith only [small] : 0≤1-2*h*u)]
    exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (le_of_eq c) d)) r)
  have a := mul_le_mul_of_nonneg_right cap (show 0≤h*u*|e| by positivity)
  have b := mul_le_mul_of_nonneg_right h1 (show 0≤C*h*ν by positivity)
  change _≤(1-h*u/4)*|e|+(W+C)*h*ν
  exact bd.trans (by nlinarith only [a,b,mul_nonneg (mul_nonneg h0 (show 0≤u from pos.le)) (abs_nonneg e)])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
