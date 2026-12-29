module
public import RKPilot.GeneralTableau.MatchedCollarActualPairing
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.FoldCubic

/-! The second time jet of the literal completed RK graph residual.
The physical time jet is computed before changing to divided height.
No flow consistency of the cutoff completion is assumed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical AdmissionJets ReferenceJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- One-variable two-jet at zero, with the second derivative rather than
the quadratic coefficient in the last slot. -/
structure TimeJet2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x v a : E) : Prop where
  regular : ContDiffAt ℝ 2 f 0
  value : f 0 = x
  first : deriv f 0 = v
  second : iteratedDeriv 2 f 0 = a

namespace TimeJet2

private theorem linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {x v a : E}
    (j : TimeJet2 f x v a) (L : E →L[ℝ] F) :
    TimeJet2 (fun t => L (f t)) (L x) (L v) (L a) := by
  refine ⟨L.contDiff.contDiffAt.comp 0 j.regular,by rw [j.value],?_,?_⟩
  · exact (L.hasFDerivAt.comp_hasDerivAt 0
      (j.first ▸ (j.regular.differentiableAt (by decide)).hasDerivAt)).deriv
  · change iteratedDeriv 2 (L ∘ f) 0 = L a
    rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left j.regular (by decide)]
    exact congrArg L (j.second ▸ rfl : iteratedFDeriv ℝ 2 f 0 (fun _ => 1) = a)

private theorem const (c : ℝ) : TimeJet2 (fun _ => c) c 0 0 :=
  ⟨contDiffAt_const,rfl,by simp,by simp [iteratedDeriv_const]⟩

private theorem identity : TimeJet2 (fun t : ℝ => t) 0 1 0 :=
  ⟨contDiffAt_id,rfl,by simp,by
    change iteratedDeriv 2 id (0:ℝ) = 0
    rw [iteratedDeriv_id]; norm_num⟩

private theorem add {f g : ℝ → ℝ} {x v a y u b : ℝ}
    (j : TimeJet2 f x v a) (k : TimeJet2 g y u b) :
    TimeJet2 (fun t => f t+g t) (x+y) (v+u) (a+b) := by
  refine ⟨j.regular.add k.regular,by rw [j.value,k.value],?_,?_⟩
  · exact ((j.first ▸ (j.regular.differentiableAt (by decide)).hasDerivAt).add
      (k.first ▸ (k.regular.differentiableAt (by decide)).hasDerivAt)).deriv
  · rw [iteratedDeriv_fun_add (by exact j.regular) (by exact k.regular),j.second,k.second]

private theorem sub {f g : ℝ → ℝ} {x v a y u b : ℝ}
    (j : TimeJet2 f x v a) (k : TimeJet2 g y u b) :
    TimeJet2 (fun t => f t-g t) (x-y) (v-u) (a-b) := by
  refine ⟨j.regular.sub k.regular,by rw [j.value,k.value],?_,?_⟩
  · exact ((j.first ▸ (j.regular.differentiableAt (by decide)).hasDerivAt).sub
      (k.first ▸ (k.regular.differentiableAt (by decide)).hasDerivAt)).deriv
  · rw [iteratedDeriv_fun_sub (by exact j.regular) (by exact k.regular),j.second,k.second]

private theorem scale {f : ℝ → ℝ} {x v a : ℝ} (j : TimeJet2 f x v a) (c : ℝ) :
    TimeJet2 (fun t => c*f t) (c*x) (c*v) (c*a) := by
  refine ⟨contDiffAt_const.mul j.regular,by rw [j.value],?_,?_⟩
  · exact ((j.first ▸ (j.regular.differentiableAt (by decide)).hasDerivAt).const_mul c).deriv
  · rw [iteratedDeriv_const_mul_field,j.second]

private theorem comp {f g : ℝ → ℝ} {x v a : ℝ} (j : TimeJet2 f x v a)
    (reg : ContDiffAt ℝ 2 g x) :
    TimeJet2 (fun t => g (f t)) (g x) (deriv g x*v)
      (v^2*iteratedDeriv 2 g x+a*deriv g x) := by
  have reg' : ContDiffAt ℝ 2 g (f 0) := j.value.symm ▸ reg
  refine ⟨reg'.comp 0 j.regular,by rw [j.value],?_,?_⟩
  · change deriv (g ∘ f) 0 = _
    rw [deriv_comp 0 (reg'.differentiableAt (by decide)) (j.regular.differentiableAt (by decide)),
      j.value,j.first]
  · change iteratedDeriv 2 (g ∘ f) 0 = _
    rw [iteratedDeriv_scomp_two reg' j.regular,j.value,j.first,j.second]
    rfl

end TimeJet2

/-- The actual simultaneous stage selector has a two-sided smooth germ
in signed time. The fallback of boxStages is not used in that germ. -/
theorem boxStages_signed_time_germ {n : ℕ} {T : Table n} {V : Plane → Plane}
    {q : Plane} {d B K σ : ℝ} (hq : ‖q‖ < d) (K0 : 0≤K)
    (row : A06.RowBound T.1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d → ‖V p-V u‖≤K*‖p-u‖)
    (reg : ContDiffAt ℝ ω V q) :
    let S := fun h : ℝ => boxStages T V d (σ*h) q
    ContDiffAt ℝ ω S 0 ∧ ∀ᶠ h in 𝓝 (0:ℝ), Stages T.1 V (σ*h) q (S h) := by
  let s₀ := fun _ : Fin n => q
  have sn : ‖s₀‖ < d := (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr (fun _ => le_rfl) |>.trans_lt hq
  have rows₀ : Stages T.1 V 0 q s₀ := by intro i; simp [s₀]
  obtain ⟨_,g,hg,g0,_,germ⟩ := stage_germ sn rows₀ K0 row lip (by simp) (fun _ => reg)
  let a := fun h : ℝ => (σ*h,q)
  have areg : ContDiff ℝ ω a := by dsimp [a]; fun_prop
  have a0 : a 0 = (0,q) := by simp [a]
  have largeg : ContDiffAt ℝ ω (g ∘ a) 0 := (a0.symm ▸ hg : ContDiffAt ℝ ω g (a 0)).comp _ areg.contDiffAt
  have al : Tendsto a (𝓝 0) (𝓝 (0,q)) := a0 ▸ areg.continuous.continuousAt.tendsto
  have small : ∀ᶠ h in 𝓝 (0:ℝ), |σ*h| * B*K≤1/2 := by
    have reg : Continuous (fun h : ℝ => |σ*h| * B*K) := by fun_prop
    exact (reg.continuousAt.eventually_lt continuousAt_const (by simp : |σ*0| * B*K < 1/2)).mono fun _ hh => hh.le
  have inside : ∀ᶠ h in 𝓝 (0:ℝ), ‖g (a h)‖<d := al.eventually
    (hg.continuousAt.norm.eventually_lt continuousAt_const (by rw [g0]; exact sn))
  have eq : ∀ᶠ h in 𝓝 (0:ℝ), boxStages T V d (σ*h) q = g (a h) ∧
      Stages T.1 V (σ*h) q (g (a h)) := by
    filter_upwards [small,inside,al.eventually germ] with h hs hi hr
    have rr : Stages T.1 V (σ*h) q (g (a h)) := hr.1
    refine ⟨boxStages_eq hi rr (fun u hu ru => ?_),rr⟩
    have con := update_contraction (p := (σ*h,q)) K0 row lip hs hu.le hi.le
    rw [show stageUpdate T.1 V (σ*h,q) u=u from (funext ru).symm,
      show stageUpdate T.1 V (σ*h,q) (g (a h))=g (a h) from (funext rr).symm] at con
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [con]))
  exact ⟨largeg.congr_of_eventuallyEq (eq.mono fun _ he => he.1),
    eq.mono fun h he => by
      change Stages T.1 V (σ*h) q (boxStages T V d (σ*h) q)
      rw [he.1]
      exact he.2⟩

/-- Order two fixes the first and second physical time derivatives of
the actual RK output. The acceleration is the physical flow acceleration
also on the inverse wing; the tableau is not replaced by a chart RK law. -/
theorem physical_signed_output_jet {n : ℕ} {T : Table n} {V : Plane → Plane}
    {q : Plane} {d B K σ : ℝ} (ord : orderTwo T) (sgn : σ^2=1)
    (hq : ‖q‖<d) (K0 : 0≤K) (row : A06.RowBound T.1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d → ‖V p-V u‖≤K*‖p-u‖)
    (reg : ContDiffAt ℝ ω V q) :
    TimeJet2 (fun h => stepOutput T.2.1 V (σ*h) q (boxStages T V d (σ*h) q))
      q (σ • V q) (fderiv ℝ V q (V q)) := by
  let S := fun h => boxStages T V d (σ*h) q
  obtain ⟨sr,rows⟩ := boxStages_signed_time_germ (σ := σ) hq K0 row lip reg
  change ContDiffAt ℝ ω S 0 at sr
  change ∀ᶠ h in 𝓝 (0:ℝ), Stages T.1 V (σ*h) q (S h) at rows
  have s0 (i : Fin n) : S 0 i=q := by
    have e := rows.self_of_nhds i
    simpa only [mul_zero,zero_smul,add_zero] using e
  let Kf (i : Fin n) := fun h => V (S h i)
  have Kr (i : Fin n) : ContDiffAt ℝ 2 (Kf i) 0 :=
    ((s0 i).symm ▸ reg.of_le (by decide) : ContDiffAt ℝ 2 V (S 0 i)).comp 0
      ((contDiffAt_pi.mp sr i).of_le (by decide))
  let Y (a : Fin n → ℝ) := fun h => σ • ∑ i, a i • Kf i h
  have Yr (a : Fin n → ℝ) : ContDiffAt ℝ 2 (Y a) 0 :=
    (ContDiffAt.sum fun i _ => (Kr i).const_smul (a i)).const_smul σ
  have Y0 (a : Fin n → ℝ) : Y a 0 = (σ*∑ i, a i) • V q := by
    simp [Y,Kf,s0,← Finset.sum_smul,smul_smul]
  have sder (i : Fin n) : deriv (fun h => S h i) 0 = (σ*T.2.2 i) • V q := by
    have law : (fun h => S h i) =ᶠ[𝓝 0] fun h => q+h • Y (T.1 i) h := by
      filter_upwards [rows] with h hr
      rw [hr i]
      simp [Y,Kf,mul_comm σ h,mul_smul]
    rw [← iteratedDeriv_one,law.iteratedDeriv_eq 1,Cubic.step_derivative q 0
      ((Yr _).of_le (by decide))]
    simp [Y0,ord.1]
  have kder (i : Fin n) : deriv (Kf i) 0 =
      (σ*T.2.2 i) • fderiv ℝ V q (V q) := by
    change deriv (V ∘ (fun h => S h i)) 0 = _
    have dV : DifferentiableAt ℝ V (S 0 i) := by rw [s0]; exact reg.differentiableAt (by decide)
    rw [fderiv_comp_deriv 0 dV ((contDiffAt_pi.mp sr i).differentiableAt (by decide)),s0,sder,map_smul]
  have Yder (a : Fin n → ℝ) : deriv (Y a) 0 =
      (σ^2 * ∑ i, a i*T.2.2 i) • fderiv ℝ V q (V q) := by
    unfold Y
    rw [deriv_fun_const_smul σ ((ContDiffAt.sum fun i _ => (Kr i).const_smul (a i)).differentiableAt (by decide)),
      deriv_fun_sum (fun i _ => ((Kr i).const_smul (a i)).differentiableAt (by decide))]
    simp_rw [deriv_fun_const_smul _ ((Kr _).differentiableAt (by decide)),kder,smul_smul]
    rw [← Finset.sum_smul,smul_smul]
    congr 1
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have output : (fun h => stepOutput T.2.1 V (σ*h) q (S h)) = fun h => q+h • Y T.2.1 h := by
    funext h
    simp [stepOutput,Y,Kf,mul_smul,mul_comm σ h]
  change TimeJet2 (fun h => stepOutput T.2.1 V (σ*h) q (S h)) _ _ _
  rw [output]
  refine ⟨contDiffAt_const.add (contDiffAt_id.smul (Yr _)),by simp,?_,?_⟩
  · rw [← iteratedDeriv_one,Cubic.step_derivative q 0 ((Yr _).of_le (by decide))]
    simp [Y0,ord.2.1]
  · rw [Cubic.step_derivative q 1 (Yr _),iteratedDeriv_one,Yder,ord.2.2,sgn]
    norm_num [smul_smul]

/-- Second physical time derivative after division by radius and
subtraction of the critical height. It is independent of the sign of
the oriented time, because the underlying physical acceleration is DF F. -/
def dividedPhysicalAcceleration {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ)
    (ν : ℝ) (z : Plane) (v : ℝ) : Plane :=
  let q := chartInput φ ν v z
  let V := vector J ν (ν*z.2)
  let a := fderiv ℝ V q (V q)
  (a.1,(a.2-deriv φ z.1*a.1-iteratedDeriv 2 φ z.1*(V q).1^2)/ν)

def transitionTangentDefect {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (ν κ : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  let rate := blendedRate J φ w ν κ χ z (Sf z)
  rate.2-deriv (fun x => Sf (x,z.2)) z.1*rate.1

/-- The quadratic coefficient of the normal residual relative to the
moving *completed* target. The curvature term carries the square of
the base cutoff, not just one copy of it. -/
def transitionQuadratic {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (ν : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  let rate := dividedPhysicalRate J φ w ν z (Sf z)
  let acc := dividedPhysicalAcceleration J φ ν z (Sf z)
  let g := fun x => Sf (x,z.2)
  (χ z*(acc.2-deriv g z.1*acc.1)-
    iteratedDeriv 2 g z.1*(χ z*rate.1)^2)/2

/-- Actual completed strip-graph residual, written using the original
physical output and the literal two cutoff formulas. -/
def completedGraphResidual {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d ν κ : ℝ) (χ Sf : Plane → ℝ) (z : Plane) (h : ℝ) : ℝ :=
  let p := chartOutput (oriented T w) J φ d ν (w.sign*h) (Sf z) z
  χ z*dividedHeight φ ν p+(1-χ z)*(1-κ*h)*Sf z-
    Sf (z.1+χ z*(p.1-z.1),z.2)

theorem literal_completed_graph_residual {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {d ν h A κ C : ℝ}
    {a1 : 1≤A} {χ Sf : Plane → ℝ} {E : ℝ → Plane ≃ₜ Plane}
    {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    (chart : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (z : Plane) (band : |Sf z|≤A) :
    P z (Sf z)-Sf (E (Sf z) z)=completedGraphResidual T J φ w d ν κ χ Sf z h := by
  have taper : normalTaper A a1 (Sf z)=1 :=
    (normalTaper A a1).one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]; change |Sf z|≤A+1/4; linarith)
  rw [chart.fixed.cutoff,taper,one_mul,(chart.normal_formula z).1 _ (by linarith)]
  unfold completedGraphResidual
  ring

set_option maxHeartbeats 1200000 in
/-- Exact second time jet on an arbitrary smooth graph slice at fixed positive
radius; no tangency has yet been used. The raw RK acceleration is the
one of the analytic physical field. -/
theorem completed_graph_residual_jet {ρ : Radii} {n : ℕ} {T : Table n}
    {J : Data ρ} {φ : ℝ → ℝ} {w : Wing} {d ν κ B K : ℝ}
    {χ Sf : Plane → ℝ} {z : Plane}
    (ord : orderTwo T) (νp : 0<ν)
    (hq : ‖chartInput φ ν (Sf z) z‖<d) (K0 : 0≤K)
    (row : A06.RowBound (oriented T w).1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d → ‖vector J ν (ν*z.2) p-vector J ν (ν*z.2) u‖≤K*‖p-u‖)
    (reg : ContDiffAt ℝ ω (vector J ν (ν*z.2)) (chartInput φ ν (Sf z) z))
    (curve : ContDiffAt ℝ 2 φ z.1)
    (graph : ContDiffAt ℝ 2 (fun x => Sf (x,z.2)) z.1) :
    TimeJet2 (completedGraphResidual T J φ w d ν κ χ Sf z) 0
      (transitionTangentDefect J φ w ν κ χ Sf z)
      (2*transitionQuadratic J φ w ν χ Sf z) := by
  let q := chartInput φ ν (Sf z) z
  let V := vector J ν (ν*z.2)
  let σ := w.sign
  let u := V q
  let a := fderiv ℝ V q u
  let p := fun h => chartOutput (oriented T w) J φ d ν (σ*h) (Sf z) z
  have sgn : σ^2=1 := by cases w <;> norm_num [σ,Wing.sign]
  have ord' : orderTwo (oriented T w) := by
    cases w
    · exact ord
    · exact (Cubic.inverse_coordinates ord).1
  have physical : TimeJet2 p q (σ • u) a :=
    physical_signed_output_jet ord' sgn hq K0 row lip reg
  have jx := physical.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have jy := physical.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
  change TimeJet2 (fun h => (p h).1) z.1 (σ*u.1) a.1 at jx
  change TimeJet2 (fun h => (p h).2) (φ z.1+ν*Sf z) (σ*u.2) a.2 at jy
  have jφ := jx.comp curve
  have jN := (jy.sub jφ).scale (1/ν)
  have jE := (TimeJet2.const z.1).add ((jx.sub (TimeJet2.const z.1)).scale (χ z))
  have jE' : TimeJet2 (fun h => z.1+χ z*((p h).1-z.1)) z.1
      (χ z*(σ*u.1)) (χ z*a.1) := by simpa using jE
  have jG := jE'.comp graph
  have jDamp := ((TimeJet2.const 1).sub (TimeJet2.identity.scale κ)).scale ((1-χ z)*Sf z)
  have jR := ((jN.scale (χ z)).add jDamp).sub jG
  have hd : (fun h => χ z*(1/ν*((p h).2-φ (p h).1))+
      (1-χ z)*Sf z*(1-κ*h)-Sf (z.1+χ z*((p h).1-z.1),z.2)) =
      completedGraphResidual T J φ w d ν κ χ Sf z := by
    funext h
    unfold completedGraphResidual dividedHeight
    dsimp only [p,σ]
    ring
  rw [hd] at jR
  convert jR using 1
  · field_simp [νp.ne']; ring
  · dsimp [transitionTangentDefect,blendedRate,dividedPhysicalRate,q,V,u,σ]
    field_simp [νp.ne']; ring
  · have sign_sq : (σ*u.1)^2=u.1^2 := by rw [mul_pow,sgn,one_mul]
    have cut_sq : (χ z*(σ*u.1))^2=(χ z)^2*u.1^2 := by rw [mul_pow,sign_sq]
    dsimp only [transitionQuadratic,dividedPhysicalRate,dividedPhysicalAcceleration]
    change 2*((χ z*((a.2-deriv φ z.1*a.1-iteratedDeriv 2 φ z.1*u.1^2)/ν-
      deriv (fun x => Sf (x,z.2)) z.1*a.1)-
      iteratedDeriv 2 (fun x => Sf (x,z.2)) z.1*(χ z*(σ*u.1))^2)/2)=_
    rw [sign_sq,cut_sq]
    field_simp [νp.ne']; ring

/-- Peano expansion of a genuine scalar time jet, with no uniformity in
radius silently inferred from the pointwise Taylor theorem. -/
theorem timeJet2_littleO {f : ℝ → ℝ} {b c : ℝ} (j : TimeJet2 f 0 b (2*c)) :
    (fun h => f h-h*b-h^2*c) =o[𝓝 (0:ℝ)] (fun h => h^2) := by
  obtain ⟨ε,ep,reg⟩ := Metric.mem_nhds_iff.mp (j.regular.eventually (by decide))
  let I := ball (0:ℝ) ε
  have z : 0∈I := mem_ball_self ep
  have t := taylor_isLittleO (n := 2) (convex_ball (0:ℝ) ε) z
    (fun h hh => (reg hh).contDiffWithinAt : ContDiffOn ℝ 2 f I)
  have at0 (k : ℕ) : iteratedDerivWithin k f I 0=iteratedDeriv k f 0 :=
    iteratedDerivWithin_of_isOpen isOpen_ball z
  have poly (h : ℝ) : taylorWithinEval f 2 I 0 h = h*b+h^2*c := by
    simp only [taylorWithinEval_succ,taylor_within_zero_eval,at0,sub_zero,j.value,
      j.second,smul_eq_mul]
    norm_num
    rw [j.first]
    ring
  change (fun h => f h-taylorWithinEval f 2 I 0 h) =o[𝓝[I] (0:ℝ)] (fun h => (h-0)^2) at t
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds 0 ep)] at t
  refine t.congr' (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => by ring)
  change f h-taylorWithinEval f 2 I 0 h = f h-h*b-h^2*c
  rw [poly]
  ring

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

