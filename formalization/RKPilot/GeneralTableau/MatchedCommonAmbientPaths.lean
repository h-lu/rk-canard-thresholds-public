module
public import RKPilot.GeneralTableau.MatchedCommonAmbientField

/-! The constructed ambient flow is literally the completed field
on a common normal strip. Its graph restriction is identified with
the accepted R09 reference trajectories by ODE uniqueness. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def normalStrip (Sf : Plane→ℝ) : Set State := {p | |p.2-Sf p.1|≤1}

def normalOpenStrip (Sf : Plane→ℝ) : Set State := {p | |p.2-Sf p.1|<1}

theorem ambient_normal_solution {n a : ℝ→ℝ} {H γ : ℝ} (Hp : 0<H)
    (ac : ContinuousOn a (Icc (-(2*H)) (2*H)))
    (lo : ∀ t∈Icc 0 H, γ≤a t)
    (der : ∀ t∈Icc (-(2*H)) (2*H), HasDerivAt n (-a t*n t) t)
    {h : ℝ} (hh : h∈Icc 0 H) :
    n h=Real.exp (-(∫ t in 0..h, a t))*n 0 ∧
      |n h|≤Real.exp (-γ*h)*|n 0| := by
  let I := fun s=>∫ t in 0..s, a t
  have ac' (s : ℝ) (hs : s∈Ioo (-(2*H)) (2*H)) : ContinuousAt a s :=
    ac.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have integrable (s : ℝ) (hs : s∈Icc 0 H) : IntervalIntegrable a volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact ac.mono (fun t ht=>⟨by linarith only [Hp,ht.1],by linarith only [Hp,ht.2,hs.2]⟩)
  have der0 (s : ℝ) (hs : s∈Icc 0 h) :
      HasDerivAt (fun t=>Real.exp (I t)*n t) 0 s := by
    have sh : s∈Icc 0 H := ⟨hs.1,hs.2.trans hh.2⟩
    have op : s∈Ioo (-(2*H)) (2*H) := ⟨by linarith only [Hp,sh.1],by linarith only [Hp,sh.2]⟩
    have ip := intervalIntegral.integral_hasDerivAt_right (integrable s sh)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo ac' s op) (ac' s op)
    have e := ((Real.hasDerivAt_exp (I s)).comp s ip).mul
      (der s ⟨op.1.le,op.2.le⟩)
    apply e.congr_deriv
    change Real.exp (I s)*a s*n s+Real.exp (I s)*(-a s*n s)=0
    ring
  have eq := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(der0 t ht).hasDerivWithinAt) (fun _ _=>le_rfl : ∀ _∈Icc 0 h, ‖(0:ℝ)‖≤‖(0:ℝ)‖)
    ⟨le_rfl,hh.1⟩ (right_mem_Icc.mpr hh.1)
  have eq' : Real.exp (I h)*n h=n 0 := by
    have z : I 0=0 := by simp [I]
    rw [z,Real.exp_zero,one_mul,norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at eq
    exact eq
  have ep : n h=Real.exp (-I h)*n 0 := by
    rw [Real.exp_neg,←eq']
    field_simp [Real.exp_ne_zero]
  have low : γ*h≤I h := by
    have e := intervalIntegral.integral_mono_on hh.1 (f:=fun _=>γ) (g:=a)
      intervalIntegrable_const (integrable h hh) (fun t ht=>lo t ⟨ht.1,ht.2.trans hh.2⟩)
    simpa [I,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using e
  refine ⟨ep,?_⟩
  rw [ep,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [low])) (abs_nonneg _)

/-- Actual ambient time map on a common strip, with normal multiplier
and reference alignment. The coefficient and all paths belong to
the same R08/R09 field. -/
structure AmbientTimeData (w : Wing) (ν κ H K γ : ℝ) (χ Sf : Plane→ℝ)
    (sat : ℝ→ℝ) (g : State→ℝ→State) (refg : Plane→ℝ→Plane) : Prop where
  short : ShortAmbientFlow (ambientCompletedRate w ν κ χ Sf sat) H K g
  exactRate : ∀ p∈normalStrip Sf, ∀ t∈Icc (-(2*H)) (2*H),
    HasDerivAt (g p) (dividedAmbientRate w ν κ χ Sf (g p t)) t
  frozen : ∀ p t, t∈Icc (-(2*H)) (2*H) → (g p t).1.2=p.1.2
  baseTravel : ∀ p t, t∈Icc (-(2*H)) (2*H) → ‖(g p t).1-p.1‖≤ν*K*|t|
  baseLip : ∀ p q t, t∈Icc (-(2*H)) (2*H) →
    ‖((g p t).1-p.1)-((g q t).1-q.1)‖≤2*ν*K*|t| *‖p-q‖
  reference : ∀ z t, t∈Icc (-(2*H)) (2*H) → g (z,Sf z) t=referenceTimeMap Sf refg t z
  normal : ∀ p∈normalStrip Sf, ∀ h∈Icc 0 H,
    let c := completedNormalDamping w ν κ χ Sf
    (g p h).2-Sf (g p h).1=
      Real.exp (-(∫ t in 0..h, c (g p t).1))*(p.2-Sf p.1) ∧
    |(g p h).2-Sf (g p h).1|≤Real.exp (-γ*h)*|p.2-Sf p.1|

theorem exists_actual_ambient_paths {w : Wing} {ν κ H K Kref γ A B : ℝ}
    {χ Sf : Plane→ℝ} {sat : ℝ→ℝ} {refg : Plane→ℝ→Plane}
    (Hp : 0<H) (K1 : 1≤K) (ν0 : 0≤ν) (_γp : 0<γ) (small : 8*H*K≤1)
    (same : ∀ v, |v|≤A+2 → sat v=v) (strip : ∀ z, |Sf z|≤A)
    (ref : boundedJointJet 6 B Sf)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (cc : Continuous (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, γ≤completedNormalDamping w ν κ χ Sf z)
    (refPath : ReferenceTimePaths w ν κ H Kref χ Sf refg)
    (jet : ∀ p, FiniteJetBound 2 K (ambientCompletedRate w ν κ χ Sf sat) p)
    (baseJet : ∀ p, FiniteJetBound 2 (ν*K) (fun p=>(ambientCompletedRate w ν κ χ Sf sat p).1) p) :
    ∃ g : State→ℝ→State, AmbientTimeData w ν κ H K γ χ Sf sat g refg := by
  obtain ⟨g,flow⟩ := ambient_flow_of_jet Hp K1 small jet
  let G := ambientCompletedRate w ν κ χ Sf sat
  let I := Icc (-(2*H)) (2*H)
  have K0 := zero_le_one.trans K1
  have A0 : 0≤A := (abs_nonneg _).trans (strip 0)
  obtain ⟨base,baseLip⟩ := ambient_base_bounds Hp ν0 K0 flow baseJet (fun _=>rfl)
  have actual (p : State) (ps : p∈normalStrip Sf) (t : ℝ) (ht : t∈I) :
      HasDerivAt (g p) (dividedAmbientRate w ν κ χ Sf (g p t)) t := by
    have v : |p.2|≤A+1 := by
      calc |p.2|=|p.2-Sf p.1+Sf p.1| := by rw [sub_add_cancel]
        _≤|p.2-Sf p.1|+|Sf p.1| := abs_add_le ..
        _≤_ := by have e : |p.2-Sf p.1|≤1 := ps; linarith only [e,strip p.1]
    have mv := (norm_snd_le (g p t-p)).trans (flow.travel p t ht)
    have tt : |t|≤2*H := abs_le.mpr ht
    have b : |(g p t).2|≤A+2 := by
      have h := abs_add_le ((g p t).2-p.2) p.2
      rw [sub_add_cancel] at h
      change |(g p t).2-p.2|≤K*|t| at mv
      nlinarith only [h,v,mv,mul_le_mul_of_nonneg_left tt K0,small]
    rw [←ambient_rate_agreement tang (same _ b)]
    exact flow.ode p t ht
  have Greg : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.mpr fun p=>(jet p).regular
  have Glip (p q : State) : ‖G p-G q‖≤K*‖p-q‖ :=
    (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>Greg.differentiable (by decide) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one]; exact (jet x).bound 1 (by decide))
      (mem_univ q) (mem_univ p)
  have reference (z : Plane) (t : ℝ) (ht : t∈I) :
      g (z,Sf z) t=referenceTimeMap Sf refg t z := by
    let f := fun s=>referenceTimeMap Sf refg s z
    have fd (s : ℝ) (hs : s∈I) : HasDerivAt f (G (f s)) s := by
      have hs' : s∈Icc (-2*H) (2*H) := by simpa only [neg_mul] using hs
      have e := (refPath.base z s hs').prodMk (refPath.normal z s hs')
      have a : G (f s)=dividedAmbientRate w ν κ χ Sf (f s) :=
        ambient_rate_agreement tang (same _ ((strip _).trans (by linarith)))
      rw [a]
      exact e
    have lip : LipschitzWith ⟨K,K0⟩ G := LipschitzWith.of_dist_le_mul
      (fun p q=>by rw [dist_eq_norm,dist_eq_norm]; exact Glip p q)
    exact ODE_solution_unique_of_mem_Icc (v:=fun _=>G) (s:=fun _=>univ) (t₀:=0)
      (fun _ _=>lip.lipschitzOnWith) ⟨by linarith,by linarith⟩
      (fun s hs=>(flow.ode _ s hs).continuousAt.continuousWithinAt)
      (fun s hs=>flow.ode _ s ⟨hs.1.le,hs.2.le⟩) (fun _ _=>mem_univ _)
      (fun s hs=>(fd s hs).continuousAt.continuousWithinAt)
      (fun s hs=>fd s ⟨hs.1.le,hs.2.le⟩) (fun _ _=>mem_univ _)
      (by simp [f,flow.initial,referenceTimeMap,refPath.initial]) ht
  refine ⟨g,⟨flow,actual,fun p t ht=>(base p t ht).1,
    fun p t ht=>(base p t ht).2,baseLip,reference,?_⟩⟩
  intro p ps h hh
  let n := fun t=>(g p t).2-Sf (g p t).1
  let c := completedNormalDamping w ν κ χ Sf
  have nd (t : ℝ) (ht : t∈I) : HasDerivAt n (-c (g p t).1*n t) t := by
    have b := actual p ps t ht
    have a := (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t b
    have v := (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt t b
    exact completed_normal_path tang (ref.1.differentiable (by decide) (g p t).1) a v
  have ac : ContinuousOn (fun t=>c (g p t).1) I :=
    cc.comp_continuousOn (fun t ht=>((flow.ode p t ht).continuousAt.fst).continuousWithinAt)
  have e := ambient_normal_solution Hp ac (fun t _=>clo _) nd hh
  have n0 : n 0=p.2-Sf p.1 := by simp [n,flow.initial]
  rw [n0] at e
  exact e

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
