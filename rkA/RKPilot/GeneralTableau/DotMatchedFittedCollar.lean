module
public import RKPilot.GeneralTableau.DotMatchedFittedReference
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- The limit is the same for all table parameters and all corrections
with a fixed quadratic budget, at a fixed positive radius as well as
uniformly over the small rectangle. -/
theorem ShiftedGraph.reference_bound {ρ : Radii} {F : Family} {θ : F.Param} {J : Data ρ}
    {φ : ℝ→ℝ} {w : Wing} {d r h A κ C ℓ Q B M H D₀ : ℝ} {U : Uniform}
    {a1 : 1 ≤ A} {χ Sf S S₀ g : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    (sh : ShiftedGraph U E P g S₀ (r^2) h A κ C ℓ Q D₀ S e)
    (chart : coupledChart (F.atParam θ) J φ U w d (r^2) h A κ C a1 χ E P D)
    (shift : CollarShift U w D₀ h g) (ref : FittedReference F J φ U w d r H A κ ℓ B M χ Sf)
    (hh : h ∈ Ioc 0 H) (kp : 0<κ) (cp : 0<C) (lp : 0<ℓ) (dp : 0<D₀) (mp : 0<M) :
    ∀ z, |S z-Sf z| ≤ (2*(M+D₀)/κ)*h := by
  have hp := hh.1
  have sl : graphSlope ℓ Sf := by
    intro z x
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => ref.flow.joint.1.differentiable (by decide) p) (fun p _ => ref.slope p)
      (mem_univ x) (mem_univ z)
  have inv (z) : S (e z) = translatedHeight P g z (S z) := by
    rw [sh.step.inverse.forward,sh.fixed.2.1]
  have err (z) : |translatedHeight P g z (Sf z)-Sf (E (Sf z) z)| ≤ (M+D₀)*h*h := by
    have eq : P z (Sf z)-Sf (E (Sf z) z) = blendedTrialDefect (F.atParam θ) J φ w d r h κ χ Sf z :=
      literal_completed_graph_residual chart z (ref.band z)
    change |P z (Sf z)+g z-Sf (E (Sf z) z)| ≤ _
    rw [add_sub_right_comm,eq]
    exact (abs_add_le ..).trans ((add_le_add (ref.value θ h hh z) (shift.size z)).trans_eq (by ring))
  have bound : ∃ b ≥ (0:ℝ), ∀ z, |S z-Sf z| ≤ b :=
    ⟨A+A,by linarith,fun z => (abs_sub ..).trans (add_le_add (sh.fixed.1 z) (ref.band z))⟩
  have loc := collar_location_decomposition (Γ:=Sf) (C₀:=0) sh.strip.blocks sh.step inv sl
    (fun z => by simp) err (by positivity) (by linarith only [sh.rates.gap_cap])
    lp.le le_rfl (add_pos mp dp).le hp hp.le (half_pos kp)
    (by linarith only [sh.rates.normal,mul_pos kp hp]) bound
  intro z
  simpa only [zero_mul,zero_add,show (M+D₀)/(κ/2)=2*(M+D₀)/κ by ring] using (loc z).1

/-- The last step from divided joint control to the physical literal
mixed jet on the full closed collar, for the trial W=Sf+h²r² V. -/
theorem collar_mixed_of_trial {U : Uniform} (valid : U.valid) (w : Wing)
    {S W Sf V : Plane → ℝ} {r h D : ℝ} {f : Graph} (φ : ℝ → ℝ)
    (err : boundedJointJet 4 (D*h^3*r^2) (S-W))
    (test : ∀ z, W z = Sf z+h^2*r^2*V z)
    (flow : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, f x L = φ x+r^2*Sf (x,L)) :
    jetBounds (fun x L => (φ x+r^2*S (x,L))-f x L-h^2*r^4*V (x,L))
      (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => D*h^3*r^4) := by
  have j := scale_joint err (r^2)
  rw [abs_of_nonneg (sq_nonneg r),show r^2*(D*h^3*r^2)=D*h^3*r^4 by ring] at j
  refine literal_mixed_bounds (n:=4) (by decide) (collar_uniqueDiff valid w)
    (uniqueDiffOn_Icc valid.2.1) ?_ j
  rintro ⟨x,L⟩ hx
  simp only [Function.uncurry_apply_pair,Pi.sub_apply,flow x hx.1 L hx.2,test]
  ring

set_option maxHeartbeats 1100000 in
/-- On a single geometry chosen for the normalized family, every trial
passing the two local tests produces a numerical collar with retained trajectories through the central crossing. No
uniform numerical comparison or choice of perturbed step is required. -/
theorem uniform_fitted_collar {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
    ∃ B₂ > (0:ℝ), ∃ A > max 1 A₀, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d/2) ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ x, |x| ≤ 3*U.δ → ContDiffAt ℝ ω (φ J) x) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      U.δ ≤ 1/8 ∧ (∃ K₀ η Bt W, CollarChartBounds Ω G F U φ R H A d K₀ η Bt W) ∧
      (∃ H₀ ∈ Ioc 0 H, ∃ M > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ w, ∃ Sf,
        FittedReference F J (φ J) U w d r H₀ A κ ℓ B₂ M (χ w) Sf) ∧
      ∃ σ > (0:ℝ), ∃ E₁ ≥ (1:ℝ), ∃ Kr > (0:ℝ), ∃ Csec > (0:ℝ), ∃ Dsec ≥ (1:ℝ),
      (∀ D₀ > (0:ℝ), ∃ H₂ ∈ Ioc 0 H, ∀ J∈G, ∀ w, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R,
        ∀ h ∈ Ioc 0 H₂, ∀ g, CollarShift U w D₀ h g →
        ∃ S e a N y, ShiftedPaste (F.atParam θ) J (φ J) U w d r h B₂ σ E₁ ((E₁+3*ℓ)/κ) Kr Csec Dsec S e a N y ∧
          ∀ H₀ M Sf, 0<M → h ∈ Ioc 0 H₀ → FittedReference F J (φ J) U w d r H₀ A κ ℓ B₂ M (χ w) Sf →
            ∀ z, |S z-Sf z| ≤ (2*(M+D₀)/κ)*h) ∧
      ∀ B > (0:ℝ), ∃ H₁ ∈ Ioc 0 H, ∃ D > (0:ℝ), ∀ J ∈ G, ∀ w, ∀ θ : F.Param,
        ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H₁, ∀ W : Plane → ℝ,
          PhysicalTrial (F.atParam θ) J (φ J) U w d r h A κ ℓ B (χ w) W →
          ∃ S e a N y, ShiftedPaste (F.atParam θ) J (φ J) U w d r h B₂ σ E₁ ((E₁+3*ℓ)/κ) Kr Csec Dsec S e a N y ∧
            boundedJointJet 4 (D*h^3*r^2) (S-W) := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,ℓ,lp,Q,qp,B₂,bp,A,ap,U,φ,d,dp,χ,K,kpos,valid,region,graph,
    lo,hi,crit,curve,cut,win,dom,d8,⟨K₀,η,Bt,Λ,geo⟩,σ,sp,E₁,e₁,Kr,kr,Csec,csec,Dsec,dsec,family⟩ :=
    uniform_shifted_collar hΩ hn F CW A₀ ℓ₀
  obtain ⟨Kc,k1,ζ,core⟩ := core_cutoff valid
  refine ⟨R,rp,H,hp,κ,kp,ℓ,lp,B₂,bp,A,ap,U,φ,d,dp,χ,K,kpos,valid,region,graph,lo,hi,
    crit,curve,cut,win,dom,d8,⟨K₀,η,Bt,Λ,geo⟩,?_,σ,sp,E₁,e₁,Kr,kr,Csec,csec,Dsec,dsec,?_,?_⟩
  · obtain ⟨Hz,hz,sel⟩ := family 1 zero_lt_one
    refine ⟨Hz,hz,reference_from_zero_shift (a1:=(le_max_left 1 A₀).trans ap.le)
      (C:=C) hΩ hn geo valid d8 cut kp bp ((le_max_left ..).trans_lt lp) hz ?_⟩
    intro J hj w θ r hr h hh
    obtain ⟨E,P,D,S₀,chart,_,_,build⟩ := sel J hj w θ r hr h hh
    have shift : CollarShift U w 1 h 0 :=
      ⟨⟨contDiff_const,fun z k _ => by
        change ‖iteratedFDeriv ℝ k (fun _ : Plane => (0:ℝ)) z‖ ≤ _
        by_cases e : k = 0
        · rw [e,norm_iteratedFDeriv_zero,norm_zero]; positivity
        rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]; positivity⟩,
        fun _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨S,e,_,_,_,sh,num,upgrade⟩ := build 0 shift
    have eq : translatedHeight P 0 = P := by funext z v; exact add_zero _
    have inv := sh.fixed
    rw [eq] at inv
    obtain ⟨high,room,sl⟩ := upgrade rfl
    exact ⟨E,P,D,S,forwardCollarBase w e,chart,inv,high,room,sl,num.incoming.numeric⟩
  · intro D₀ d₀
    obtain ⟨H₂,h₂,choose⟩ := family D₀ d₀
    refine ⟨H₂,h₂,?_⟩
    intro J hj w θ r hr h hh g shift
    obtain ⟨E,P,D,S₀,chart,_,_,build⟩ := choose J hj w θ r hr h hh
    obtain ⟨S,e,a,N,y,sh,num,_⟩ := build g shift
    refine ⟨S,e,a,N,y,num,?_⟩
    intro H₀ M Sf mp hh₀ ref
    exact sh.reference_bound chart shift ref hh₀ kp cp
      (zero_lt_one.trans_le ((le_max_left ..).trans lp.le)) d₀ mp
  intro B bp'
  let M := 2^7*(Kc+1)*B
  have mp : 0 < M := by dsimp [M]; positivity
  obtain ⟨H₀,h₀,selected⟩ := family M mp
  let H₁ := min H₀ (min 1 (1/(2*M)))
  have h₁ : H₁ ∈ Ioc 0 H := ⟨lt_min h₀.1 (lt_min zero_lt_one (by positivity)),
    (min_le_left ..).trans h₀.2⟩
  let Z := max (max 1 B₂) (max B (2^4*Kc*B))
  have z1 : 1 ≤ Z := (le_max_left ..).trans (le_max_left ..)
  have z2 : B₂ ≤ Z := (le_max_right ..).trans (le_max_left ..)
  have z3 : B ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have z4 : 2^4*Kc*B ≤ Z := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨D,dp',bound⟩ := strip_trial_uniform (by positivity : 0 ≤ C+1) kp
    (by positivity : 0 ≤ Q+1) z1
  refine ⟨H₁,h₁,D,dp',?_⟩
  intro J hj w θ r hr h hh W trial
  have h' := hh.2
  simp only [H₁,le_min_iff] at h'
  have small : M*h ≤ 1/2 :=
    by linarith only [(le_div_iff₀ (by positivity : 0 < 2*M)).mp h'.2.2]
  obtain ⟨E,P,D₀,S₀,chart,_,jets,build⟩ := selected J hj w θ r hr h ⟨hh.1,h'.1⟩
  obtain ⟨shift,res⟩ := trial.globalize chart (cut w) (core w) k1 bp'.le
  obtain ⟨S,e,a,N,y,sh,num,_⟩ := build _ shift
  refine ⟨S,e,a,N,y,num,?_⟩
  exact bound sh.strip sh.rates sh.step sh.fixed
    (shift.higher chart jets hh.1 (sq_nonneg r) small)
    (smaller_joint num.incoming.numeric.joint (by decide) z2) (smaller_joint trial.size le_rfl z3)
    trial.strip trial.slope hr.1 (geo.radii r hr).1 hh.1 h'.2.1 (smaller_joint res le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z4 (by positivity)) (sq_nonneg r)))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
