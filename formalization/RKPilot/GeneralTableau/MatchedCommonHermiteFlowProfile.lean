module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeFiniteTransport
import all RKPilot.GeneralTableau.MatchedCommonShiftedFlowReference
import all RKPilot.GeneralTableau.FlowResponseGreen

/-! R29. The excess in inner coordinates of the *same* admitted real-flow
comparison graph. Its equation, the positive fast denominator and the
finite terminal datum come from R27, not a choice of a parabola orbit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Unshifted inner graph excess over the canonical parabola. -/
def actualFlowExcess (f : Selection) (w : Wing) (r L z : ℝ) : ℝ :=
  orientedFlowHeight f w (r*z,L)/r^2-z^2+1/2

def excessSpatialSlope (g : ℝ→ℝ) (l z : ℝ) : ℝ :=
  (2*z*g z-l)/(1/2-g z)

theorem actual_excess_geometry {U : Uniform} {f : Selection} {w : Wing} {r L : ℝ}
    (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) :
    let g := actualFlowExcess f w r L
    let I := Icc 0 (U.δ/r)
    ContinuousOn g I ∧
    (∀ z∈I, (1/2-g z)∈Icc (1/16:ℝ) 3) ∧
    ∀ z∈I, HasDerivWithinAt g (excessSpatialSlope g (outward w*r*L) z) I z := by
  dsimp only
  let g := actualFlowExcess f w r L
  let I := Icc 0 (U.δ/r)
  have map : MapsTo (fun z : ℝ=>(r*z,L)) I (comparatorRectangle U) := by
    intro z hz
    exact ⟨⟨mul_nonneg rp.le hz.1, by
      have b := (le_div_iff₀ rp).mp hz.2
      linarith only [b]⟩,hl⟩
  have gc : ContinuousOn g I := by
    unfold g actualFlowExcess
    exact (((geom.continuous.comp (by fun_prop) map).div_const _).sub
      (show ContinuousOn (fun z : ℝ=>z^2) I by fun_prop)).add continuousOn_const
  have fast (z : ℝ) (hz : z∈I) : 1/2-g z=comparatorFast f w r (r*z,L) := by
    unfold g actualFlowExcess comparatorFast
    dsimp only
    field_simp [rp.ne']; ring
  refine ⟨gc,fun z hz=> (fast z hz) ▸ geom.fast _ (map hz),?_⟩
  intro z hz
  have lin : HasDerivWithinAt (fun z : ℝ=>r*z) r I z := by
    simpa using ((hasDerivAt_id z).const_mul r).hasDerivWithinAt
  have d := (geom.spatial (r*z,L) (map hz)).comp z lin (fun x hx=>(map hx).1)
  have e := ((d.div_const (r^2)).sub ((hasDerivAt_id z).pow 2).hasDerivWithinAt).add_const (1/2)
  have pos : 0<1/2-g z := by rw [fast z hz]; exact lt_of_lt_of_le (by norm_num) (geom.fast _ (map hz)).1
  have eq : comparatorFlowSlope f w r (r*z,L)*r/r^2-2*z =
      excessSpatialSlope g (outward w*r*L) z := by
    unfold comparatorFlowSlope excessSpatialSlope
    dsimp only
    rw [←fast z hz]
    calc
      _ = (z-outward w*r*L)/(1/2-g z)-2*z := by
        field_simp [rp.ne']
      _ = _ := by
        apply (eq_div_iff pos.ne').mpr
        rw [sub_mul,div_mul_cancel₀ _ pos.ne']
        ring
  rw [←eq]
  change HasDerivWithinAt (fun x=>orientedFlowHeight f w (r*x,L)/r^2-x^2+1/2) _ I z
  convert e using 1
  · rfl
  · norm_num [id]

/-- A rate envelope with the *actual* terminal contribution retained. The
exponential is estimated only after solving the finite response equation. -/
theorem actual_excess_finite_envelope {U : Uniform} {f : Selection} {w : Wing} {r L z : ℝ}
    (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) (hz : z∈Icc 0 (U.δ/r)) :
    let g := actualFlowExcess f w r L
    |g z|≤(5/2)*Real.exp (-(U.δ/r-z)^2/3)+16*comparatorGaussianMass*(r*|L|) := by
  let g := actualFlowExcess f w r L
  let Z := U.δ/r
  let l := outward w*r*L
  let c := Z-z
  let I := Icc 0 c
  let p := fun s : ℝ=>g (z+s)
  let a := fun s : ℝ=>2*(z+s)/(1/2-p s)
  let b := fun s : ℝ=> -l/(1/2-p s)
  obtain ⟨gc,fast,der⟩ := actual_excess_geometry rp hl geom
  change ContinuousOn g (Icc 0 Z) at gc
  have cp : 0≤c := sub_nonneg.mpr hz.2
  have map : MapsTo (fun s : ℝ=>z+s) I (Icc 0 Z) := by
    intro s hs
    exact ⟨add_nonneg hz.1 hs.1,by have e : s≤Z-z:=hs.2; linarith only [e]⟩
  have pc : ContinuousOn p I := gc.comp (by fun_prop) map
  have pos (s : ℝ) (hs : s∈I) : 0<1/2-p s := lt_of_lt_of_le (by norm_num) (fast _ (map hs)).1
  have ac : ContinuousOn a I := ((continuousOn_const.add continuousOn_id).const_mul 2).div
    (continuousOn_const.sub pc) (fun s hs=>(pos s hs).ne')
  have bc : ContinuousOn b I := continuousOn_const.div (continuousOn_const.sub pc) (fun s hs=>(pos s hs).ne')
  have var (s : ℝ) (hs : s∈I) : HasDerivWithinAt p (a s*p s+b s) I s := by
    have line : HasDerivWithinAt (fun v : ℝ=>z+v) 1 I s :=
      ((hasDerivAt_id s).const_add z).hasDerivWithinAt
    have d := (der _ (map hs)).comp s line map
    have eq : excessSpatialSlope g l (z+s)*1=a s*p s+b s := by
      unfold excessSpatialSlope a b p
      ring
    exact eq ▸ d
  have rel := inward_response cp ac bc pc var (show c∈I from ⟨cp,le_rfl⟩)
  let K := responseKernel a
  have kb (s : ℝ) (hs : s∈I) : K s≤Real.exp (-s^2/3) := by
    have low (u : ℝ) (hu : u∈Icc 0 s) : 2*u/3≤a u := by
      have hi : u∈I := ⟨hu.1,hu.2.trans hs.2⟩
      unfold a
      apply (le_div_iff₀ (pos u hi)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (fast _ (map hi)).2 (show 0≤2*u/3 by have := hu.1; positivity),hz.1]
    have C : Continuous (fun u : ℝ=>2*u/3) := by fun_prop
    have ai : IntervalIntegrable a volume 0 s := (ac.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have bound := intervalIntegral.integral_mono_on hs.1 (C.intervalIntegrable 0 s) ai low
    have F (u : ℝ) : HasDerivAt (fun t : ℝ=>t^2/3) (2*u/3) u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>F u) (C.intervalIntegrable 0 s)] at bound
    unfold K responseKernel
    apply Real.exp_le_exp.mpr
    norm_num at bound
    linarith only [bound]
  have lg : |l|=r*|L| := by
    unfold l; rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
  have force (s : ℝ) (hs : s∈I) : |b s|≤16*|l| := by
    unfold b
    rw [abs_div,abs_neg,abs_of_pos (pos s hs)]
    apply (div_le_iff₀ (pos s hs)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (fast _ (map hs)).1 (show 0≤16*|l| by positivity)]
  have kc : ContinuousOn K I := by
    have aint : IntegrableOn a (Icc 0 c) volume := ac.integrableOn_compact isCompact_Icc
    have v := intervalIntegral.continuousOn_primitive_interval (μ:=volume) (by rw [uIcc_of_le cp]; exact aint)
    rw [uIcc_of_le cp] at v
    exact Real.continuous_exp.comp_continuousOn v.neg
  have bound (s : ℝ) (hs : s∈Icc 0 c) : |K s*b s|≤16*|l| *Real.exp (-s^2/144) := by
    rw [abs_mul,abs_of_pos (responseKernel_positive a s)]
    have ke : K s≤Real.exp (-s^2/144) := (kb s hs).trans (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg s]))
    exact (mul_le_mul ke (force s hs) (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
  have ki : IntervalIntegrable (fun s=>|K s*b s|) volume 0 c := ((kc.mul bc).abs).intervalIntegrable_of_Icc cp
  have ci : Continuous (fun s : ℝ=>16*|l| *Real.exp (-s^2/144)) := by fun_prop
  have integ := intervalIntegral.integral_mono_on cp ki (ci.intervalIntegrable 0 c) bound
  rw [intervalIntegral.integral_const_mul] at integ
  have intBound := (intervalIntegral.abs_integral_le_integral_abs cp (f:=fun s=>K s*b s) (μ:=volume)).trans
    (integ.trans (mul_le_mul_of_nonneg_left (comparator_gaussian_mass_bound cp) (by positivity)))
  have last : |p c|≤5/2 := by
    have e := fast (z+c) (map ⟨cp,le_rfl⟩)
    dsimp [p] at *
    exact abs_le.mpr ⟨by linarith only [e.2],by linarith only [e.1]⟩
  have term : |K c*p c|≤(5/2)*Real.exp (-c^2/3) := by
    rw [abs_mul,abs_of_pos (responseKernel_positive a c)]
    exact (mul_le_mul (kb c ⟨cp,le_rfl⟩) last (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
  change p 0=K c*p c-∫ s in 0..c,K s*b s at rel
  change |g z|≤_
  rw [show g z=p 0 by simp [p],rel]
  exact ((abs_sub ..).trans (add_le_add term intBound)).trans_eq (by rw [lg]; unfold c Z; ring)

/-- For the retained inner segment a fixed physical buffer to the original
flow endpoint makes the finite terminal contribution uniformly O(r²).
The detuning term is still O(r|L|); no relation between h and r is used. -/
def actualExcessBudget (U : Uniform) : ℝ :=
  1920/U.δ^2+16*comparatorGaussianMass+1

theorem actual_excess_budget_pos {U : Uniform} (valid : U.valid) :
    0<actualExcessBudget U := by
  unfold actualExcessBudget
  have := comparatorGaussianMass_nonneg
  have := valid.1
  positivity

theorem actual_excess_buffer_bound {U : Uniform} {f : Selection} {w : Wing} {r L z : ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (z0 : 0≤z) (room : z≤15*(U.δ/r)/16) :
    |actualFlowExcess f w r L z|+|outward w*r*L|≤actualExcessBudget U*(r^2+r*|L|) := by
  let Z := U.δ/r
  have Zp : 0<Z := div_pos valid.1 rp
  have hz : z∈Icc 0 Z := ⟨z0,by linarith only [room,Zp]⟩
  have e := actual_excess_finite_envelope rp hl geom hz
  dsimp only at e
  have cpos : 0<Z-z := by linarith only [room,Zp]
  have pow : (Z/16)^2≤(Z-z)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [room]) 2
  have tail : Real.exp (-(Z-z)^2/3)≤768/Z^2 := by
    have b := Real.add_one_le_exp ((Z-z)^2/3)
    rw [show -(Z-z)^2/3= -((Z-z)^2/3) by ring,Real.exp_neg,
      inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos Zp)]
    nlinarith only [pow,b]
  have tail' : (5/2)*Real.exp (-(Z-z)^2/3)≤(1920/U.δ^2)*r^2 := by
    have a := mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ)≤5/2)
    convert a using 1
    unfold Z
    field_simp [rp.ne',valid.1.ne']; ring
  have lg : |outward w*r*L|=r*|L| := by rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
  rw [lg]
  change _≤actualExcessBudget U*(r^2+r*|L|)
  unfold actualExcessBudget
  have B0 := comparatorGaussianMass_nonneg
  nlinarith only [e,tail',mul_nonneg (show 0≤1920/U.δ^2 by positivity) (show 0≤r*|L| by positivity),
    mul_nonneg (show 0≤16*comparatorGaussianMass+1 by positivity) (sq_nonneg r)]

/-- Smoothness of the actual excess on the closed bridge, obtained from
its rational tangency equation with the certified positive divisor.
Only interior sources use unrestricted derivatives. -/
theorem actual_excess_smooth {U : Uniform} {f : Selection} {w : Wing} {r L : ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) :
    let g := actualFlowExcess f w r L
    let Z := U.δ/r
    ContDiffOn ℝ 3 g (Icc 0 Z) ∧
    ∀ x∈Ioo 0 Z, (1/2-g x)*deriv g x=2*x*g x-outward w*r*L := by
  let g := actualFlowExcess f w r L
  let Z := U.δ/r
  let l := outward w*r*L
  let I := Icc 0 Z
  have Zp : 0<Z := div_pos valid.1 rp
  have uid := uniqueDiffOn_Icc Zp
  obtain ⟨gc,fast,der⟩ := actual_excess_geometry rp hl geom
  have ne (x : ℝ) (hx : x∈I) : 1/2-g x≠0 := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/16) (fast x hx).1).ne'
  have diff : DifferentiableOn ℝ g I := fun x hx=>(der x hx).differentiableWithinAt
  have eq : EqOn (derivWithin g I) (excessSpatialSlope g l) I :=
    fun x hx=>(der x hx).derivWithin (uid x hx)
  have lift (n : ℕ) (h : ContDiffOn ℝ n g I) : ContDiffOn ℝ (n+1 : ℕ) g I := by
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_derivWithin uid).mpr
    refine ⟨diff,by simp,?_⟩
    apply ContDiffOn.congr _ eq
    unfold excessSpatialSlope
    exact ContDiffOn.div (by fun_prop) (by fun_prop) ne
  have zero : ContDiffOn ℝ 0 g I := contDiffOn_zero.mpr gc
  refine ⟨lift 2 (lift 1 (lift 0 zero)),?_⟩
  intro x hx
  have d := (der x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rw [d.deriv,excessSpatialSlope,mul_div_cancel₀ _ (ne x (Ioo_subset_Icc_self hx))]

private theorem physical_excess_tangent_jets {g : ℝ→ℝ} {l Z : ℝ}
    (smooth : ContDiffOn ℝ 3 g (Icc 0 Z))
    (law : ∀ x∈Ioo 0 Z,(1/2-g x)*deriv g x=(2*x+(0:ℝ))*g x-l) {x : ℝ} (hx : x ∈ Ioo 0 Z) :
    let a := 1/2-g x
    let m := 2*x+(0:ℝ)
    let p := deriv g x
    let b := iteratedDeriv 2 g x
    a*(2+b) - (m+p)*p = 1 ∧
    a*iteratedDeriv 3 g x = 2*(2+b)*p+(m+p)*b := by
  have interior {y : ℝ} (hy : y ∈ Ioo 0 Z) : ContDiffAt ℝ 3 g y :=
    smooth.contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have first {y : ℝ} (hy : y ∈ Ioo 0 Z) : HasDerivAt g (deriv g y) y :=
    ((interior hy).differentiableAt (by norm_num)).hasDerivAt
  have second {y : ℝ} (hy : y ∈ Ioo 0 Z) : HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    exact ((interior hy).derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num) |>.hasDerivAt
  have hm (y : ℝ) : HasDerivAt (fun u : ℝ => 2*u+(0:ℝ)) 2 y := by
    convert! ((hasDerivAt_id y).const_mul 2).add_const (0:ℝ) using 1; simp
  have differentiated {y : ℝ} (hy : y ∈ Ioo 0 Z) :
      (1/2-g y)*(2+iteratedDeriv 2 g y) - (2*y+(0:ℝ)+deriv g y)*deriv g y = 1 := by
    have eq : (fun u => (1/2-g u)*deriv g u) =ᶠ[𝓝 y] fun u => (2*u+(0:ℝ))*g u-l :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun u hu => law u hu
    have left := ((first hy).const_sub (1/2)).mul (second hy)
    have right := ((hm y).mul (first hy)).sub_const l
    have d := (left.congr_of_eventuallyEq eq.symm).unique right
    linarith only [d]
  refine ⟨differentiated hx,?_⟩
  have third : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    exact (((interior hx).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have eq : (fun u => (1/2-g u)*(2+iteratedDeriv 2 g u)-(2*u+(0:ℝ)+deriv g u)*deriv g u) =ᶠ[𝓝 x]
      fun _ => 1 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ hu => differentiated hu
  have left := (((first hx).const_sub (1/2)).mul (third.const_add 2)).sub
    (((hm x).add (second hx)).mul (second hx))
  have d := (left.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const x (1:ℝ))
  simp only [Pi.add_apply] at d
  linarith only [d]


private theorem physical_excess_jet_bounds {g : ℝ→ℝ} {l Z x R η M : ℝ}
    (smooth : ContDiffOn ℝ 3 g (Icc 0 Z))
    (law : ∀ x∈Ioo 0 Z,(1/2-g x)*deriv g x=(2*x+(0:ℝ))*g x-l)
    (hx : x ∈ Ioo 0 Z) (small : η≤1/4) (M1 : 1≤M) (smallp : 4*R*η≤M)
    (hR : 1+|2*x+(0:ℝ)| ≤ R) (hη : |g x|+|l| ≤ η) :
    |deriv g x| ≤ 4*R*η ∧ |2+iteratedDeriv 2 g x| ≤ 8*M^2*R ∧
      |iteratedDeriv 3 g x| ≤ 512*M^2*R^3*η := by
  let m := 2*x+(0:ℝ)
  let a := 1/2-g x
  let p := deriv g x
  let b := iteratedDeriv 2 g x
  let c := iteratedDeriv 3 g x
  have ha : 1/4 ≤ a := by dsimp [a]; linarith only [hη,small,le_abs_self (g x),abs_nonneg l]
  have ha0 : 0 < a := by linarith
  have hr : 1 ≤ R := by linarith [abs_nonneg (2*x+(0:ℝ))]
  have hr0 := zero_le_one.trans hr
  have he : 0 ≤ η := by linarith [abs_nonneg (g x),abs_nonneg l]
  have ht : a*p = m*g x-l := law x hx
  have e₁ : |p| ≤ 4*R*η := by
    have bound := (abs_sub (m*g x) l)
    rw [← ht,abs_mul,abs_mul,abs_of_pos ha0] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_right ha (abs_nonneg p),
      mul_le_mul_of_nonneg_left hη hr0,mul_le_mul_of_nonneg_right hr (abs_nonneg l),
      mul_le_mul_of_nonneg_right (show |m| ≤ R by dsimp [m]; linarith) (abs_nonneg (g x))]
  have hp : |p|≤M := e₁.trans smallp
  have M0 := zero_le_one.trans M1
  have M2 : 1≤M^2 := one_le_pow₀ M1
  have hmp : |m+p| ≤ M*R := (abs_add_le ..).trans (by
    have a := mul_le_mul_of_nonneg_right M1 (abs_nonneg m)
    have b := mul_le_mul_of_nonneg_left hR M0
    linarith only [a,b,hp])
  obtain ⟨h₂,h₃⟩ := physical_excess_tangent_jets smooth law hx
  change a*(2+b)-(m+p)*p=1 at h₂
  change a*c=2*(2+b)*p+(m+p)*b at h₃
  have e₂ : |2+b| ≤ 8*M^2*R := by
    have e : a*(2+b) = 1+(m+p)*p := by linarith only [h₂]
    have bound := abs_add_le (1 : ℝ) ((m+p)*p)
    rw [← e,abs_mul,abs_of_pos ha0,abs_one,abs_mul] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_right ha (abs_nonneg (2+b)),hr,
      mul_le_mul hmp hp (abs_nonneg _) (by positivity : 0≤M*R),mul_le_mul M2 hr (by norm_num : (0:ℝ)≤1) (by positivity : 0≤M^2)]
  have bη : |b| ≤ 32*M*R^2*η := by
    have e : a*b = 2*g x+(m+p)*p := by dsimp [a] at h₂ ⊢; linarith only [h₂]
    have bound := abs_add_le (2*g x) ((m+p)*p)
    rw [← e,abs_mul,abs_of_pos ha0,abs_mul,abs_mul] at bound
    norm_num at bound
    have lift : η ≤ R^2*η := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith [sq_nonneg (R-1)]) he
    nlinarith only [bound,lift,show 0 ≤ R^2*η by positivity,hη,abs_nonneg l,mul_le_mul hmp e₁ (abs_nonneg _) (by positivity : 0≤M*R),
      mul_le_mul_of_nonneg_right M1 (show 0≤R^2*η by positivity),
      mul_le_mul_of_nonneg_right ha (abs_nonneg b)]
  refine ⟨e₁,e₂,?_⟩
  have bound := abs_add_le (2*(2+b)*p) ((m+p)*b)
  rw [← h₃,abs_mul,abs_of_pos ha0,abs_mul,abs_mul,abs_mul] at bound
  norm_num at bound
  have lift := mul_le_mul_of_nonneg_right hr (show 0 ≤ M^2*R^2*η by positivity)
  change |c| ≤ _
  nlinarith only [bound,show 0 ≤ R^3*η by positivity,mul_le_mul e₂ e₁ (abs_nonneg _) (show 0 ≤ 8*M^2*R by positivity),
    mul_le_mul hmp bη (abs_nonneg _) (by positivity : 0≤M*R),lift,mul_le_mul_of_nonneg_right ha (abs_nonneg c)]


private theorem physical_excess_graph_remainder {g : ℝ→ℝ} {l Z x y R η M : ℝ}
    (smooth : ContDiffOn ℝ 3 g (Icc 0 Z))
    (law : ∀ x∈Ioo 0 Z,(1/2-g x)*deriv g x=(2*x+(0:ℝ))*g x-l)
    (small : η≤1/4) (M1 : 1≤M) (smallp : 4*R*η≤M)
    (hx : x ∈ Ioo 0 Z) (hy : y ∈ Icc 0 x)
    (weight : ∀ u ∈ Icc y x, 1+|2*u+(0:ℝ)| ≤ R ∧ |g u|+|l| ≤ η) :
    |g y-g x-deriv g x*(y-x)-iteratedDeriv 2 g x*(y-x)^2/2| ≤
      512*M^2*R^3*η*|y-x|^3 := by
  rcases hy.2.eq_or_lt with rfl | hyx
  · simp
  have segment : uIcc x y ⊆ Icc 0 Z := uIcc_subset_Icc (Ioo_subset_Icc_self hx) ⟨hy.1,hy.2.trans hx.2.le⟩
  obtain ⟨w,hw,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 2)
    hyx.ne' (smooth.mono segment)
  have atx := smooth.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have restrict (j : ℕ) (hj : j ≤ 3) : iteratedDerivWithin j g (uIcc x y) x = iteratedDeriv j g x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hyx.ne')
      (atx.of_le (by exact_mod_cast hj)) left_mem_uIcc
  have poly : taylorWithinEval g 2 (uIcc x y) x y =
      g x+deriv g x*(y-x)+iteratedDeriv 2 g x*(y-x)^2/2 := by
    simp only [taylorWithinEval_succ,taylor_within_zero_eval,restrict 1 (by decide),
      restrict 2 (by decide),iteratedDeriv_one,smul_eq_mul]
    norm_num
    ring
  rw [uIoo_of_ge hyx.le] at hw
  obtain ⟨wR,wη⟩ := weight w (Ioo_subset_Icc_self hw)
  have d₃ := (physical_excess_jet_bounds smooth law ⟨hy.1.trans_lt hw.1,hw.2.trans hx.2⟩ small M1 smallp wR wη).2.2
  rw [show g y-g x-deriv g x*(y-x)-iteratedDeriv 2 g x*(y-x)^2/2 =
    g y-taylorWithinEval g 2 (uIcc x y) x y by rw [poly]; ring,eq,abs_div,abs_mul,abs_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right d₃ (show 0 ≤ |y-x|^3 by positivity),
    show 0 ≤ |iteratedDeriv 3 g w| *|y-x|^3 by positivity]


/-- On the exact comparator segment, the tangency/Hessian balances and
third-order Taylor remainder necessary for the first Hermite coefficient.
The endpoint y may be zero. No derivatives of a big-O statement are used. -/
theorem actual_excess_segment_taylor {U : Uniform} {f : Selection} {w : Wing}
    {r L x y η M : ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (hx : x∈Ioo 0 (U.δ/r)) (hy : y∈Icc 0 x)
    (small : η≤1/4) (M1 : 1≤M) (smallp : 4*(1+2*x)*η≤M)
    (env : ∀ u∈Icc y x, |actualFlowExcess f w r L u|+|outward w*r*L|≤η) :
    let g := actualFlowExcess f w r L
    let p := deriv g x
    let b := iteratedDeriv 2 g x
    let R := 1+2*x
    (1/2-g x)*p=2*x*g x-outward w*r*L ∧
    (1/2-g x)*(2+b)-(2*x+p)*p=1 ∧
    |p|≤4*R*η ∧ |2+b|≤8*M^2*R ∧
    |g y-g x-p*(y-x)-b*(y-x)^2/2|≤512*M^2*R^3*η*|y-x|^3 := by
  let g := actualFlowExcess f w r L
  let l := outward w*r*L
  let R := 1+2*x
  obtain ⟨smooth,law⟩ := actual_excess_smooth valid rp hl geom
  have law' : ∀ u∈Ioo 0 (U.δ/r),(1/2-g u)*deriv g u=(2*u+(0:ℝ))*g u-l := by
    intro u hu; simpa [g,l] using law u hu
  have weight (u : ℝ) (hu : u∈Icc y x) : 1+|2*u+(0:ℝ)|≤R ∧ |g u|+|l|≤η := by
    refine ⟨?_,env u hu⟩
    rw [add_zero,abs_of_nonneg (mul_nonneg (by norm_num) (hy.1.trans hu.1))]
    unfold R; linarith only [hu.2]
  obtain ⟨p,b,_⟩ := physical_excess_jet_bounds smooth law' hx small M1 smallp
    (weight x ⟨hy.2,le_rfl⟩).1 (env x ⟨hy.2,le_rfl⟩)
  exact ⟨law x hx,by simpa only [add_zero] using (physical_excess_tangent_jets smooth law' hx).1,
    p,b,physical_excess_graph_remainder smooth law' small M1 smallp hx hy weight⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
