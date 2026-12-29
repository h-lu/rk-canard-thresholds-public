module
public import RKPilot.GeneralTableau.MatchedCollarFirstResponseLaw
public import RKPilot.GeneralTableau.MatchedCollarResolvent

/-! Solve the response equation before identifying it as the limit of
the actual graphs. Removing the curvature term by an exact derivative
gauge makes the order-six reference regularity sufficient for the
accepted global transport resolvent. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem jet_mono' {f : Plane→ℝ} {n m : ℕ} {B D : ℝ}
    (j : boundedJointJet n B f) (mn : m≤n) (bd : B≤D) :
    boundedJointJet m D f :=
  ⟨j.1.of_le (by exact_mod_cast mn),fun p k hk => (j.2 p k (hk.trans mn)).trans bd⟩

private theorem jet_from_points {n : ℕ} {B : ℝ} {f : Plane→ℝ}
    (j : ∀ p, FiniteJetBound n B f p) : boundedJointJet n B f :=
  ⟨contDiff_iff_contDiffAt.mpr (fun p => (j p).regular),fun p k hk => (j p).bound k hk⟩

private theorem jet_point {n : ℕ} {B : ℝ} {f : Plane→ℝ}
    (j : boundedJointJet n B f) (p : Plane) : FiniteJetBound n B f p :=
  ⟨j.1.contDiffAt,j.2 p⟩

private def BddJet (n : ℕ) (f : Plane→ℝ) : Prop :=
  ∃ B≥(0:ℝ), boundedJointJet n B f

namespace BddJet
private theorem of_jet {n : ℕ} {B : ℝ} {f : Plane→ℝ} (j : boundedJointJet n B f) :
    BddJet n f := ⟨max 0 B,le_max_left ..,jet_mono' j le_rfl (le_max_right ..)⟩

private theorem const (n : ℕ) (a : ℝ) : BddJet n (fun _ => a) :=
  of_jet (jet_from_points fun p => FiniteJetBound.const a le_rfl n p)

private theorem add {n : ℕ} {f g : Plane→ℝ} (j : BddJet n f) (k : BddJet n g) :
    BddJet n (fun p => f p+g p) := by
  obtain ⟨B,_,j⟩ := j
  obtain ⟨C,_,k⟩ := k
  exact of_jet (jet_from_points fun p => (jet_point j p).add (jet_point k p))

private theorem sub {n : ℕ} {f g : Plane→ℝ} (j : BddJet n f) (k : BddJet n g) :
    BddJet n (fun p => f p-g p) := by
  obtain ⟨B,_,j⟩ := j
  obtain ⟨C,_,k⟩ := k
  exact of_jet (jet_from_points fun p => (jet_point j p).sub (jet_point k p))

private theorem mul {n : ℕ} {f g : Plane→ℝ} (j : BddJet n f) (k : BddJet n g) :
    BddJet n (fun p => f p*g p) := by
  obtain ⟨B,_,j⟩ := j
  obtain ⟨C,_,k⟩ := k
  exact of_jet (jet_from_points fun p => (jet_point j p).mul (jet_point k p))

private theorem scale {n : ℕ} {f : Plane→ℝ} (j : BddJet n f) (a : ℝ) :
    BddJet n (fun p => a*f p) := (const n a).mul j

private theorem lower {n m : ℕ} {f : Plane→ℝ} (j : BddJet n f) (le : m≤n) :
    BddJet m f := by
  obtain ⟨B,b,j⟩ := j
  exact ⟨B,b,jet_mono' j le le_rfl⟩

private theorem partialJet {n : ℕ} {f : Plane→ℝ} (j : BddJet (n+1) f) :
    BddJet n (axisPartial (1,0) f) := by
  obtain ⟨B,b,j⟩ := j
  exact ⟨B,b,axis_partial_jet (by norm_num [Prod.norm_def]) j⟩

end BddJet

-- All polynomials in x here carry the actual compactly supported cutoff.
private theorem cutoff_coordinate_jets {U : Uniform} {w : Wing} {χ : Plane→ℝ} {K : ℝ}
    (cut : ChartCutoff U w χ K) :
    BddJet 5 χ ∧ BddJet 5 (fun z => χ z*z.1) ∧ BddJet 5 (fun z => χ z*z.1^2) := by
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  have masked (f : Plane→ℝ) (reg : ContDiff ℝ ∞ f) : BddJet 5 (fun z => χ z*f z) := by
    obtain ⟨B,b,j⟩ := compact_finite_jet_bound compact (fun _ _ => reg.contDiffAt) 5
    obtain ⟨M,_,cutbound⟩ := chart_cutoff_finite_jet cut (zero_le_one.trans b)
    exact BddJet.of_jet (cutbound j)
  exact ⟨by simpa using masked (fun _ => 1) contDiff_const,
    masked Prod.fst contDiff_fst,masked (fun z => z.1^2) (by fun_prop)⟩

def responseCurvatureGauge (w : Wing) (ν : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : ℝ :=
  -responseBase w ν χ Sf z*axisPartial (1,0) Sf z/2

def responseRegularSource (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : ℝ :=
  responseRawQuadratic ν χ Sf z+
    responseBase w ν χ Sf z*axisPartial (1,0) (responseBase w ν χ Sf) z*
      axisPartial (1,0) Sf z/2-
    responseDamping w ν κ χ Sf z*responseCurvatureGauge w ν χ Sf z

private theorem axis_product {f g : Plane→ℝ} (fr : Differentiable ℝ f)
    (gr : Differentiable ℝ g) (z : Plane) :
    axisPartial (1,0) (fun p => f p*g p) z =
      axisPartial (1,0) f z*g z+f z*axisPartial (1,0) g z := by
  unfold axisPartial
  have eq := ((fr z).hasFDerivAt.mul (gr z).hasFDerivAt).fderiv
  change fderiv ℝ (fun p => f p*g p) z=_ at eq
  rw [eq]
  simp [smul_eq_mul]
  ring

private theorem curvature_gauge_identity {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ}
    (ch : ContDiff ℝ ∞ χ) (sf : ContDiff ℝ 6 Sf) (z : Plane) :
    responseForcing w ν χ Sf z=
      responseRegularSource w ν κ χ Sf z+
        responseBase w ν χ Sf z*axisPartial (1,0) (responseCurvatureGauge w ν χ Sf) z+
        responseDamping w ν κ χ Sf z*responseCurvatureGauge w ν χ Sf z := by
  let b := responseBase w ν χ Sf
  let v := axisPartial (1,0) Sf
  have br : Differentiable ℝ b := by
    unfold b responseBase
    exact (((differentiable_const _).mul (ch.differentiable (by decide))).mul (sf.differentiable (by decide)))
  have vr : Differentiable ℝ v := by
    have r : ContDiff ℝ 5 (axisPartial (1,0) Sf) :=
      (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp (sf.fderiv_right (by decide))
    exact r.differentiable (by decide)
  have gauge : responseCurvatureGauge w ν χ Sf = fun p => (-1/2:ℝ)*(b p*v p) := by
    funext p
    simp only [responseCurvatureGauge,b,v]
    ring
  have dv : axisPartial (1,0) (responseCurvatureGauge w ν χ Sf) z =
      -(axisPartial (1,0) b z*v z+b z*axisPartial (1,0) v z)/2 := by
    rw [gauge,axis_product (f:=fun _ => (-1/2:ℝ)) (g:=fun p => b p*v p)
      (differentiable_const _) (by exact br.mul vr)]
    rw [axis_product br vr]
    simp [axisPartial]
    ring
  rw [responseForcing,responseRegularSource,dv]
  dsimp only [b,v]
  ring

set_option maxHeartbeats 1000000 in
/-- Uniform radius face for existence of a bounded, C^4 solution of the
exact first response equation, using the unchanged cutoff on the plane.
Only the detuning-zero restriction will be identified with graph
variation. The second derivative of the reference in the forcing is
handled without postulating a seventh reference jet. -/
theorem canonical_response_transport {U : Uniform} {w : Wing}
    {χ : Plane→ℝ} {K B κ : ℝ}
    (valid : U.valid) (cut : ChartCutoff U w χ K) (κp : 0<κ) (B0 : 0≤B) :
    ∃ η>0, ∀ {ν : ℝ}, 0<ν → ν≤η → ∀ {Sf : Plane→ℝ}, boundedJointJet 6 B Sf →
      ∃ V : Plane→ℝ, ∃ C≥(0:ℝ), boundedJointJet 4 C V ∧
        ∀ z, responseBase w ν χ Sf z*axisPartial (1,0) V z+
          responseDamping w ν κ χ Sf z*V z=responseForcing w ν χ Sf z := by
  obtain ⟨M,M1,product⟩ := chart_cutoff_finite_jet cut B0
  let c₀ := min κ (7*U.δ/8)/2
  have c₀p : 0<c₀ := half_pos (lt_min κp (by linarith only [valid.1]))
  let η := min (c₀/(B+1)) (c₀/(20*M))
  have Mp : 0<M := zero_lt_one.trans_le M1
  refine ⟨η,lt_min (div_pos c₀p (by positivity)) (div_pos c₀p (by positivity)),?_⟩
  intro ν νp small Sf jet
  have s1 := (le_div_iff₀ (by positivity : 0<B+1)).mp (small.trans (min_le_left .. : η≤_))
  have s2 := (le_div_iff₀ (by positivity : 0<20*M)).mp (small.trans (min_le_right .. : η≤_))
  let b := responseBase w ν χ Sf
  let d := responseDamping w ν κ χ Sf
  let G := responseCurvatureGauge w ν χ Sf
  let R := responseRegularSource w ν κ χ Sf
  have lo : ∀ z, c₀≤d z :=
    response_damping_lower valid cut κp νp.le jet (by change ν*B≤c₀; linarith only [s1,νp])
  have bj : boundedJointJet 5 (ν*M) b := by
    have cp := product (fun z _ => (jet_point jet z).mono (by decide) le_rfl)
    have eq : b=(fun z => (-ν*w.sign) • (χ z*Sf z)) := by funext z; simp [b,responseBase,smul_eq_mul,mul_assoc]
    rw [eq]
    refine jet_from_points (fun z => ((jet_point cp z).smul (-ν*w.sign)).mono le_rfl ?_)
    rw [abs_mul,abs_neg,abs_of_pos νp,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],mul_one]
  obtain ⟨cj,xj,x2j⟩ := cutoff_coordinate_jets cut
  have vj := BddJet.of_jet (jet_mono' jet (show (5:ℕ)≤6 by decide) le_rfl)
  have v1j := (BddJet.of_jet jet).partialJet (n:=5)
  have bj6 : BddJet 6 b := by
    -- The cutoff product is bounded also at order six.
    have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Kc,Kc1,Kcjet⟩ := compact_finite_jet_bound compact
      (fun _ _ => cut.smooth.contDiffAt) 6
    have all : ∀ z, FiniteJetBound 6 ((2:ℝ)^6*max 0 Kc*max 0 B) (fun p => χ p*Sf p) z := by
      intro z
      by_cases hz : z∈chartRectangle U
      · exact (Kcjet z hz).mul (jet_point jet z)
      · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
        have zero : (fun p => χ p*Sf p) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
          filter_upwards [closed.isOpen_compl.mem_nhds hz] with p hp
          have eq : χ p=0 := by
            by_contra ne
            obtain ⟨hx,hl⟩ := cut.support p ne
            exact hp ⟨abs_le.mp hx.1,hl⟩
          simp [eq]
        exact (FiniteJetBound.const (0:ℝ) (by simp; positivity) 6 z).congr_eventuallyEq zero.symm
    have a := BddJet.of_jet (jet_from_points all)
    have eq : b=(fun z => (-ν*w.sign)*(χ z*Sf z)) := by funext z; simp [b,responseBase,mul_assoc]
    rw [eq]
    exact a.scale _
  have b5 := BddJet.of_jet bj
  have dJ : BddJet 5 d := by
    have e : d=(fun z => κ*(1-χ z)-(2*w.sign)*(χ z*z.1)-
      (ν*w.sign)*(χ z*axisPartial (1,0) Sf z)) := by funext z; dsimp [d,responseDamping]; ring
    rw [e]
    exact ((((BddJet.const 5 1).sub cj).scale κ).sub (xj.scale _)).sub ((cj.mul v1j).scale _)
  have GJ : BddJet 5 G := by
    have e : G=(fun z => (-1/2:ℝ)*(b z*axisPartial (1,0) Sf z)) := by
      funext z
      dsimp [G,responseCurvatureGauge,b]; ring
    rw [e]
    exact (b5.mul v1j).scale _
  have rawJ : BddJet 5 (responseRawQuadratic ν χ Sf) := by
    have v2 := (BddJet.const 5 1).add (vj.scale 2)
    have e : responseRawQuadratic ν χ Sf=(fun z => (1/2:ℝ)*
      (2*((χ z*z.1^2)*(1+2*Sf z))-ν*((χ z*Sf z)*(1+2*Sf z))+
        ν*((χ z*z.1)*(1+2*Sf z)*axisPartial (1,0) Sf z))) := by
      funext z; dsimp [responseRawQuadratic]; ring
    rw [e]
    exact ((((x2j.mul v2).scale 2).sub (((cj.mul vj).mul v2).scale ν)).add
      (((xj.mul v2).mul v1j).scale ν)).scale _
  have RJ : BddJet 5 R := by
    have e : R=(fun z => responseRawQuadratic ν χ Sf z+(1/2:ℝ)*
      (b z*axisPartial (1,0) b z*axisPartial (1,0) Sf z)-d z*G z) := by
      funext z; dsimp [R,responseRegularSource,b,d,G]; ring
    rw [e]
    exact (rawJ.add (((b5.mul (bj6.partialJet (n:=5))).mul v1j).scale _)).sub (dJ.mul GJ)
  obtain ⟨Md,Md0,dj⟩ := dJ
  obtain ⟨Mr,Mr0,rj⟩ := RJ
  obtain ⟨Z,zj,law⟩ := transportStep_global_pde c₀p (mul_nonneg νp.le Mp.le)
    Md0 Mr0 lo (by change 5*(ν*M)≤c₀/4; linarith only [s2]) bj dj rj
  obtain ⟨C,C0,vJ⟩ := (BddJet.of_jet zj).add (GJ.lower (by decide : (4:ℕ)≤5))
  refine ⟨fun z => Z z+G z,C,C0,vJ,fun z => ?_⟩
  have gz : Differentiable ℝ G := by
    obtain ⟨_,_,j⟩ := GJ
    exact j.1.differentiable (by decide)
  have ze : axisPartial (1,0) (fun p => Z p+G p) z =
      axisPartial (1,0) Z z+axisPartial (1,0) G z := by
    unfold axisPartial
    have eq := ((zj.1.differentiable (by decide) z).hasFDerivAt.add (gz z).hasFDerivAt).fderiv
    change fderiv ℝ (fun p => Z p+G p) z=_ at eq
    rw [eq]
    rfl
  rw [ze,curvature_gauge_identity cut.smooth jet.1]
  have lawz := law z
  change b z*axisPartial (1,0) Z z+d z*Z z=R z at lawz
  change b z*(axisPartial (1,0) Z z+axisPartial (1,0) G z)+d z*(Z z+G z)=
    R z+b z*axisPartial (1,0) G z+d z*G z
  linear_combination lawz

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
