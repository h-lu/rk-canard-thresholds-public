module
public import RKPilot.GeneralTableau.DotMatchedReferenceCurvature
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Speed and admitted faces for a *specified* zero-step limit, retaining
the completed tangency on the open set. The drift uses the true forward
mesh as in AdmissionFlowCollar. -/
theorem flow_collar_of_specified_limit {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {w : Wing} {d r Bₛ Bt K : ℝ}
    {h : ℕ → ℝ} {S : ℕ → Plane → ℝ} {e : ℕ → Plane ≃ₜ Plane}
    (u : Ultrafilter ℕ) (valid : U.valid) (region : U.stageRegion=ball 0 d)
    (graphRegion : U.graphRegion=ball 0 (d/2)) (dp : 0<d) (rp : 0<r)
    (K0 : 0≤K)
    (row : A06.RowBound T.1 Bt) (wt : ∑ j, |T.2.1 j|≤Bt) (ord : orderTwo T)
    (curve : ∀ x, |x|≤3*U.δ → ContDiffAt ℝ ω φ x)
    (bound : ∀ L∈Icc U.Llo U.Lhi, ∀ p, ‖p‖≤d → ‖vector J (r^2) (r^2*L) p‖≤K)
    (lip : ∀ L∈Icc U.Llo U.Lhi, ∀ p q, ‖p‖≤d → ‖q‖≤d →
      ‖vector J (r^2) (r^2*L) p-vector J (r^2) (r^2*L) q‖≤K*‖p-q‖)
    (hl : Tendsto h (u : Filter ℕ) (𝓝 0)) (hp : ∀ i, 0<h i)
    (g : ∀ i, NumericCollarData J T U φ w d r (h i) Bₛ (S i) (e i))
    {Sf : Plane → ℝ} {κ Kχ : ℝ} {χ : Plane → ℝ} (cut : ChartCutoff U w χ Kχ)
    (sj : boundedJointJet 6 Bₛ Sf) (sl : ∀ z, Tendsto (fun i => S i z) (u : Filter ℕ) (𝓝 (Sf z)))
    (tan : ∀ z, χ z ≠ 0 → transitionTangentDefect J φ w (r^2) κ χ Sf z=0) :
    FlowCollarData J U φ w d r Bₛ Sf := by
  let ν := r^2
  have vp : 0<ν := sq_pos_of_pos rp
  let P := collarGraphPoint φ ν Sf
  let Pi := fun i => collarGraphPoint φ ν (S i)
  let E := 2*Bt^2*K^2
  have W0 : 0≤E := by dsimp [E]; positivity
  have pl (z : Plane) : Tendsto (fun i => Pi i z) (u : Filter ℕ) (𝓝 (P z)) :=
    tendsto_const_nhds.prodMk_nhds (((sl z).const_mul ν).const_add (φ z.1))
  have room (z : Plane) (hz : z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi) : ‖P z‖≤3*d/8 :=
    le_of_tendsto (pl z).norm (Eventually.of_forall fun i => (g i).room z hz)
  have mixed : jetBounds (fun x L => (φ x+r^2*Sf (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi) 4 2
      (fun _ => Bₛ*r^2) := by
    apply literal_mixed_bounds (n := 6) (f := fun p => r^2*Sf p) (by decide)
    · exact collar_uniqueDiff valid w
    · exact uniqueDiffOn_Icc valid.2.1
    · intro p _
      change φ p.1+r^2*Sf p-φ p.1=r^2*Sf p
      ring
    · exact scaled_joint_jet sj
  refine ⟨sj,mixed,fun z hz => ⟨room z hz,?_⟩,?_⟩
  · rw [graphRegion,mem_ball_zero_iff]
    exact (room z hz).trans_lt (by linarith only [dp])
  intro x hx L hL
  let z : Plane := (x,L)
  have hz : z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hL⟩
  let V := vector J ν (ν*L)
  let O := fun i => Pi i (e i z)
  let a := fun i => (e i z).1-x
  let b := fun i => (O i).2-(Pi i z).2
  let v := V (P z)
  have mesh (i : ℕ) := (g i).forward z hz
  have alo (i : ℕ) : U.driftLo*h i*ν≤a i := (mesh i).2.1
  have ahi (i : ℕ) : a i≤U.driftHi*h i*ν := (mesh i).2.2.1
  have vcont : ContinuousOn V (closedBall (0:Plane) d) := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨K,K0⟩) _).continuousOn
    intro p hp q hq
    rw [dist_eq_norm,dist_eq_norm]
    exact lip L hL p q (by simpa using hp) (by simpa using hq)
  have pimem (i : ℕ) : Pi i z∈closedBall (0:Plane) d :=
    mem_closedBall_zero_iff.mpr ((g i).room z hz |>.trans (by linarith only [dp]))
  have pmem : P z∈closedBall (0:Plane) d :=
    mem_closedBall_zero_iff.mpr ((room z hz).trans (by linarith only [dp]))
  have vl : Tendsto (fun i => V (Pi i z)) (u : Filter ℕ) (𝓝 v) :=
    (vcont (P z) pmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨pl z,Eventually.of_forall pimem⟩)
  have small : ∀ᶠ i in (u : Filter ℕ), h i*Bt*K<1/2 := by
    have t : Tendsto (fun i => h i*Bt*K) (u : Filter ℕ) (𝓝 0) := by simpa using (hl.mul_const Bt).mul_const K
    exact t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have err : ∀ᶠ i in (u : Filter ℕ), |a i-h i*(V (Pi i z)).1|≤E*(h i)^2 ∧
      |b i-h i*(V (Pi i z)).2|≤E*(h i)^2 := by
    filter_upwards [small] with i hs
    have br : branch T V U.stageRegion 1 (h i) (Pi i z) (O i) := ((mesh i).2.2.2 _).mpr rfl
    have er := continued_endpoint_error (region ▸ br) (hp i).le row wt ord.2.1 K0
      (by simpa [abs_of_pos (hp i)] using hs.le) (lip L hL)
    have normerr : ‖O i-Pi i z-h i • V (Pi i z)‖≤E*(h i)^2 := by
      have b := mul_le_mul_of_nonneg_left (bound L hL _ (mem_closedBall_zero_iff.mp (pimem i)))
        (show 0≤2*Bt^2*K*(h i)^2 by positivity)
      refine (by simpa only [one_mul] using er : ‖O i-Pi i z-h i • V (Pi i z)‖≤
        2*Bt^2*K*(h i)^2*‖V (Pi i z)‖).trans (b.trans_eq (by dsimp [E]; ring))
    exact ⟨(norm_fst_le _).trans normerr,(norm_snd_le _).trans normerr⟩
  have errdiv {t s H : ℝ} (pos : 0<H) (e : |t-H*s|≤E*H^2) :
      |t/H-s|≤E*H := by
    rw [show t/H-s=(t-H*s)/H by field_simp,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact e.trans_eq (by ring)
  have al := error_tendsto (a := fun i => a i/h i) hl (continuous_fst.continuousAt.tendsto.comp vl)
    (err.mono fun i hi => errdiv (hp i) hi.1)
  have speed : v.1∈Icc (U.driftLo*ν) (U.driftHi*ν) := isClosed_Icc.mem_of_tendsto al
    (Eventually.of_forall fun i => ⟨(le_div_iff₀ (hp i)).mpr (by nlinarith only [alo i]),
      (div_le_iff₀ (hp i)).mpr (by nlinarith only [ahi i])⟩)
  have t := plateau_tangent vp cut (cut.collar_base hz)
    (tan z (by rw [cut.plateau _ (cut.collar_base hz)]; exact one_ne_zero))
  have phireg := (curve x ((collar_coordinate_bound valid w hx).trans
    (by linarith only [valid.1]))).differentiableAt (by decide)
  have der := (slice_reg_two (z:=z) (sj.1.contDiffAt.of_le (by decide))).differentiableAt (by decide)
  have md : HasDerivAt (fun x => φ x+ν*Sf (x,L))
      (deriv φ x+ν*deriv (fun t => Sf (t,L)) x) x :=
    phireg.hasDerivAt.add (der.hasDerivAt.const_mul ν)
  have reader := md.hasDerivWithinAt.derivWithin (collar_uniqueDiff valid w x hx)
  change v.2=derivWithin (fun x => φ x+ν*Sf (x,L)) (collar U.δ w) x*v.1 ∧ _ ∧ _
  rw [reader]
  exact ⟨t,speed.1,speed.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
