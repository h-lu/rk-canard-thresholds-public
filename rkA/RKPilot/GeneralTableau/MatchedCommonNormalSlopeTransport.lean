module
public import RKPilot.GeneralTableau.MatchedCommonNormalSlopeDefect
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Reference-normal slope transport for the actual completed
numerical map. The varying normal damping contributes an explicit
base-dependent forcing proportional to the input graph height
displacement. The cubic numerical defect is retained as an
additional forcing, and all estimates are pulled back by the
actual near-identity numerical inverse. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Interval
noncomputable section

def ambientNormalWeight (c : Plane→ℝ) (g : State→ℝ→State) (h : ℝ) (p : State) : ℝ :=
  Real.exp (-(∫ t in (0:ℝ)..h, c (g p t).1))

theorem exp_nonpositive_lip {x y : ℝ} (hx : x≤0) (hy : y≤0) :
    |Real.exp x-Real.exp y|≤|x-y| := by
  have e := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha=>(Real.hasDerivAt_exp a).hasDerivWithinAt)
    (fun a ha=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr ha)
    hy hx
  simpa only [Real.norm_eq_abs,one_mul] using e

set_option maxHeartbeats 1500000 in
/-- The normal factor along the actual ambient time paths. Its
dependence on the initial state has Lipschitz budget 2 Mc h,
including base-dependent damping. This is not a reference
transport operator or a graph selector. -/
theorem ambient_normal_weight_bounds {G : State→State} {g : State→ℝ→State}
    {c : Plane→ℝ} {H K h lam Mc : ℝ}
    (Hp : 0<H) (hh : h∈Icc 0 H) (lam0 : 0≤lam) (Mc0 : 0≤Mc)
    (flow : ShortAmbientFlow G H K g)
    (cj : boundedJointJet 5 Mc c) (clo : ∀ z, lam≤c z) :
    (∀ p, 0≤ambientNormalWeight c g h p ∧ ambientNormalWeight c g h p≤Real.exp (-(lam*h))) ∧
    ∀ p q, |ambientNormalWeight c g h p-ambientNormalWeight c g h q|≤2*Mc*h*‖p-q‖ := by
  have ht (t : ℝ) (hth : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [hth.1,Hp],by linarith only [hth.2,hh.2,Hp]⟩
  have pathReg (p : State) : ContinuousOn (g p) (Icc (0:ℝ) h) :=
    fun t hth=>(flow.ode p t (ht t hth)).continuousAt.continuousWithinAt
  have cReg := cj.1.continuous
  have ci (p : State) : IntervalIntegrable (fun t=>c (g p t).1) volume 0 h :=
    (cReg.comp_continuousOn (pathReg p).fst).intervalIntegrable_of_Icc hh.1
  let I := fun p : State=>∫ t in (0:ℝ)..h, c (g p t).1
  have lo (p : State) : lam*h≤I p := by
    have e := intervalIntegral.integral_mono_on hh.1 (intervalIntegrable_const (c:=lam)) (ci p)
      (fun t _=>clo (g p t).1)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm h lam] at e
    exact e
  have I0 (p : State) : 0≤I p := (mul_nonneg lam0 hh.1).trans (lo p)
  have a (p : State) : ambientNormalWeight c g h p=Real.exp (-(I p)) := rfl
  refine ⟨fun p=>⟨Real.exp_nonneg _,Real.exp_le_exp.mpr (neg_le_neg (lo p))⟩,?_⟩
  intro p q
  have slope := (bounded_slope (by decide : (1:ℕ)≤5) cj).2
  have bd (t : ℝ) (hth : t∈Icc (0:ℝ) h) :
      ‖c (g p t).1-c (g q t).1‖≤2*Mc*‖p-q‖ := by
    rw [Real.norm_eq_abs]
    calc _≤Mc*‖(g p t).1-(g q t).1‖ := slope _ _
      _≤Mc*(2*‖p-q‖) := mul_le_mul_of_nonneg_left
        ((norm_fst_le (g p t-g q t)).trans (flow.lip p q t (ht t hth))) Mc0
      _=_ := by ring
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=h)
    (f:=fun t=>c (g p t).1-c (g q t).1) (C:=2*Mc*‖p-q‖)
    (fun t th=>by rw [uIoc_of_le hh.1] at th; exact bd t ⟨th.1.le,th.2⟩)
  rw [intervalIntegral.integral_sub (ci p) (ci q),Real.norm_eq_abs,sub_zero,abs_of_nonneg hh.1] at e
  rw [a p,a q]
  calc _≤|-(I p)- -(I q)| := exp_nonpositive_lip (neg_nonpos.mpr (I0 p)) (neg_nonpos.mpr (I0 q))
    _=|I p-I q| := by rw [show -(I p)- -(I q)=-(I p-I q) by ring,abs_neg]
    _≤2*Mc*‖p-q‖*h := e
    _=_ := by ring

set_option maxHeartbeats 1800000 in
/-- Restrict the ambient cubic normal defect to a C¹ test graph.
The mean-value inequality is applied in the base along the graph,
so the evaluated state never leaves the actual normal strip. -/
theorem normal_defect_graph_lip {Sf S : Plane→ℝ} {P F : State→State} {C L : ℝ}
    (C0 : 0≤C) (L1 : 1≤L) (sr : ContDiff ℝ 1 S)
    (ss : ∀ z, (z,S z)∈normalStrip Sf)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 C (relativeNormalDefect Sf P F) p) :
    ∀ z u, |relativeNormalDefect Sf P F (z,S z)-relativeNormalDefect Sf P F (u,S u)|≤C*L*‖z-u‖ := by
  let lift := fun z=>(z,S z)
  let d := relativeNormalDefect Sf P F
  let E := fun z=>d (lift z)
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have lip : LipschitzWith ⟨L,zero_le_one.trans L1⟩ lift :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm]
      exact numerical_graph_lift_lip L1 sl z u
  have ld (z : Plane) : ‖fderiv ℝ lift z‖≤L := norm_fderiv_le_of_lipschitz ℝ lip
  have der (z : Plane) : HasFDerivAt E
      ((fderiv ℝ d (lift z)).comp (fderiv ℝ lift z)) z :=
    (((dj (lift z) (ss z)).regular.differentiableAt (by decide)).hasFDerivAt.comp z
      (lr.differentiable (by decide) z).hasFDerivAt)
  have db (z : Plane) : ‖fderiv ℝ E z‖≤C*L := by
    have a : ‖fderiv ℝ d (lift z)‖≤C := by
      rw [←norm_iteratedFDeriv_one]; exact (dj (lift z) (ss z)).bound 1 le_rfl
    rw [(der z).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul a (ld z) (norm_nonneg _) C0)
  intro z u
  exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>(der x).differentiableAt) (fun x _=>db x) (mem_univ u) (mem_univ z)

set_option maxHeartbeats 1500000 in
/-- The pre-aligned normal slope recurrence. Even the exact flow
factor is state dependent, so M L E is an indispensable forcing
apart from the numerical C¹ defect. -/
theorem relative_normal_prealigned_lip {Sf S : Plane→ℝ} {P F : State→State}
    {a : State→ℝ} {L E J Q M C : ℝ}
    (L1 : 1≤L) (_E0 : 0≤E) (Q0 : 0≤Q) (M0 : 0≤M) (C0 : 0≤C)
    (sr : ContDiff ℝ 1 S) (ss : ∀ z, (z,S z)∈normalStrip Sf)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (height : ∀ z, |S z-Sf z|≤E)
    (rel : ∀ z u, |(S z-Sf z)-(S u-Sf u)|≤J*‖z-u‖)
    (aBound : ∀ p, 0≤a p ∧ a p≤Q) (aLip : ∀ p q, |a p-a q|≤M*‖p-q‖)
    (flowEq : ∀ p∈normalStrip Sf, relativeNormalOutput Sf F p=a p*(p.2-Sf p.1))
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 C (relativeNormalDefect Sf P F) p) :
    ∀ z u,
      |relativeNormalOutput Sf P (z,S z)-relativeNormalOutput Sf P (u,S u)|≤
        (Q*J+M*L*E+C*L)*‖z-u‖ := by
  intro z u
  let p : State := (z,S z)
  let q : State := (u,S u)
  have lip := (aLip p q).trans (mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl z u) M0)
  have fbd : |relativeNormalOutput Sf F p-relativeNormalOutput Sf F q|≤(Q*J+M*L*E)*‖z-u‖ := by
    rw [flowEq p (ss z),flowEq q (ss u)]
    change |a p*(S z-Sf z)-a q*(S u-Sf u)|≤_
    rw [show a p*(S z-Sf z)-a q*(S u-Sf u)=
      a p*((S z-Sf z)-(S u-Sf u))+(a p-a q)*(S u-Sf u) by ring]
    calc _≤|a p*((S z-Sf z)-(S u-Sf u))|+|(a p-a q)*(S u-Sf u)| := abs_add_le ..
      _=a p*|(S z-Sf z)-(S u-Sf u)|+|a p-a q| * |S u-Sf u| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (aBound p).1]
      _≤Q*(J*‖z-u‖)+(M*(L*‖z-u‖))*E :=
        add_le_add (mul_le_mul (aBound p).2 (rel z u) (abs_nonneg _) Q0)
          (mul_le_mul lip (height u) (abs_nonneg _) (by positivity))
      _=_ := by ring
  have e := normal_defect_graph_lip C0 L1 sr ss sl dj z u
  have eq : relativeNormalOutput Sf P p-relativeNormalOutput Sf P q=
      (relativeNormalOutput Sf F p-relativeNormalOutput Sf F q)+
        (relativeNormalDefect Sf P F p-relativeNormalDefect Sf P F q) := by
    unfold relativeNormalDefect
    ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add fbd e).trans_eq (by ring))

/-- Coefficient of the actual relative graph slope before pulling
back by the inverse numerical base. -/
def relativeSlopeBudget (lam Mc L E J N h : ℝ) : ℝ :=
  Real.exp (-(lam*h))*J+2*Mc*h*L*E+N*h^3*L

set_option maxHeartbeats 2200000 in
/-- Actual first derivative transport about the same R12 reference.
The denominator 1−νDhL is the actual numerical base lower bound,
and the numerator retains the variable-damping and RK defect
forcing. The output graph and source inverse are C¹. -/
theorem ambient_relative_slope_transport {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {ν κ H K γ A B D Cd h L E J Mc lam : ℝ}
    {χ : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H)
    (B0 : 0≤B) (D0 : 0≤D) (Cd0 : 0≤Cd) (Mc0 : 0≤Mc) (lam0 : 0≤lam)
    (L1 : 1≤L) (E0 : 0≤E) (J0 : 0≤J) (small : 0<1-ν*D*h*L)
    (ref : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (sr : ContDiff ℝ 1 S) (ss : ∀ z, (z,S z)∈normalStrip Sf)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (height : ∀ z, |S z-Sf z|≤E)
    (rel : ∀ z u, |(S z-Sf z)-(S u-Sf u)|≤J*‖z-u‖)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (invLip : ∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) (invDiff : ∀ z, DifferentiableAt ℝ σ z)
    (pj : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧ FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (dj : ∀ p∈normalStrip Sf,
      FiniteJetBound 1 (Cd*h^3) (fun q=>P q-g q h) p ∧
      FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p) :
    let β := 1-ν*D*h*L
    let C := relativeSlopeBudget lam Mc L E J ((1+3*B)*Cd) h
    ContDiff ℝ 1 σ ∧ ContDiff ℝ 1 (numericalGraphHeight P S σ) ∧
    (∀ z u, β*‖σ z-σ u‖≤‖z-u‖) ∧
    (∀ z u,
      β*|(numericalGraphHeight P S σ z-Sf z)-(numericalGraphHeight P S σ u-Sf u)|≤C*‖z-u‖) ∧
    ∀ z, β*‖fderiv ℝ (fun u=>numericalGraphHeight P S σ u-Sf u) z‖≤C := by
  let β := 1-ν*D*h*L
  let N := (1+3*B)*Cd
  let C := relativeSlopeBudget lam Mc L E J N h
  let F := fun p=>g p h
  let c := completedNormalDamping w ν κ χ Sf
  let a := ambientNormalWeight c g h
  have h0 := hh.1
  have L0 := zero_le_one.trans L1
  have N0 : 0≤N := by positivity
  have C0 : 0≤C := by unfold C relativeSlopeBudget; positivity
  have cap (z : Plane) : |S z|≤A+1 := by
    have b := abs_add_le (S z-Sf z) (Sf z)
    rw [sub_add_cancel] at b
    have e : |S z-Sf z|≤1 := ss z
    linarith only [b,e,strip z]
  obtain ⟨iReg,oReg⟩ := numerical_aligned_C1 cap sr left right invLip invDiff (fun p hv=>(pj p hv).1)
  have base := numerical_inverse_sharp_bound (show 0≤ν*D*h by positivity) L1 cap sl right (fun p hv=>(pj p hv).2)
  have weight := ambient_normal_weight_bounds Hp hh lam0 Mc0 flow.short cj clo
  have normal (p : State) (ps : p∈normalStrip Sf) : relativeNormalOutput Sf F p=a p*(p.2-Sf p.1) :=
    (flow.normal p ps h hh).1
  have defj := ambient_relative_normal_defect_jets B0 ν1 Hp hh Cd0 ref strip flow.short
    (fun p hv=>(pj p hv).1) dj
  have pre := relative_normal_prealigned_lip L1 E0 (Real.exp_nonneg (-(lam*h)))
    (show 0≤2*Mc*h by positivity) (show 0≤N*h^3 by positivity)
    sr ss sl height rel weight.1 weight.2 normal defj
  let Y := fun z=>numericalGraphHeight P S σ z-Sf z
  have read (z : Plane) : relativeNormalOutput Sf P (σ z,S (σ z))=Y z := by
    unfold relativeNormalOutput Y numericalGraphHeight
    rw [show (P (σ z,S (σ z))).1=z from right z]
  have b (z u : Plane) : β*|Y z-Y u|≤C*‖z-u‖ := by
    rw [←read z,←read u]
    calc _≤β*(C*‖σ z-σ u‖) := mul_le_mul_of_nonneg_left (pre (σ z) (σ u)) small.le
      _=C*(β*‖σ z-σ u‖) := by ring
      _≤_ := mul_le_mul_of_nonneg_left (base z u) C0
  have βp : 0<β := small
  have outLip : LipschitzWith ⟨C/β,div_nonneg C0 βp.le⟩ Y :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
      change |Y z-Y u|≤C/β*‖z-u‖
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ βp).mpr
      rw [mul_comm |Y z-Y u| β]
      exact b z u
  refine ⟨iReg,oReg,base,b,fun z=>?_⟩
  have e : ‖fderiv ℝ Y z‖≤C/β := norm_fderiv_le_of_lipschitz ℝ outLip
  exact (mul_le_mul_of_nonneg_left e βp.le).trans_eq (by
    change β*(C/β)=C
    field_simp [ne_of_gt βp])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
