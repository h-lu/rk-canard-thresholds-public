module
public import RKPilot.GeneralTableau.UniformInnerFlow
public import RKPilot.GeneralTableau.FlowMixedDerivative
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.Field

/-! The exact detuning variation along each of the two genuine continuous
graphs. The coefficients use the original holomorphic data evaluated on
the selected trajectory, not the limiting polynomial fold. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {r d K B Bₗₗ : ℝ} {Y : Plane → ℝ}

def flowState (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : Plane × Plane :=
  (innerPoint w r Y p,(r^2,r^2*p.2))

def flowRates {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : Plane :=
  physicalRates J (flowState w r Y p)

def dividedFast {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : ℝ :=
  (flowRates J w r Y p).1/r^2

def heightRateColumn {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : Plane :=
  fderiv ℝ (physicalRates J) (flowState w r Y p) ((0,1),0)

def lambdaRateColumn {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : Plane :=
  fderiv ℝ (physicalRates J) (flowState w r Y p) (0,(0,1))

/-- The derivative of the actual physical ordinate, divided by r³. -/
def responseColumn (U : Uniform) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : ℝ :=
  fderivWithin ℝ Y (innerDomain U r) p (0,1)/r^3

/-- Coefficient of the normal detuning variation in the outward coordinate.
This is the linearization of the actual spatial quotient. -/
def responseRate {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) :=
  let A := dividedFast J w r Y p
  let g := (flowRates J w r Y p).2
  let c := heightRateColumn J w r Y p
  outward w*(r*c.2/A-(g/r)*c.1/A^2)

/-- Inhomogeneous detuning term, including the direct derivative of the
fast rate in the denominator. Omitting the latter would lose D+2. -/
def responseForcing {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) :=
  let A := dividedFast J w r Y p
  let g := (flowRates J w r Y p).2
  let c := lambdaRateColumn J w r Y p
  outward w*(c.2/A-(g/r)*(c.1/r)/A^2)

/-- Local regularity of the full real four-argument rates at points of
the original analytic domain. -/
theorem physical_rates_regular {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    {p : Plane × Plane} (hp : coords p.1 p.2.1 p.2.2 ∈ disc ρ) :
    ContDiffAt ℝ ω (physicalRates J) p := by
  rw [physical_repr]
  have h := (rates_analytic hn hj hp).contDiffAt (n := ω)
  have c : ContDiffAt ℂ ω (complexParts J) (insertCoords p) := by
    rw [insert_eq]
    exact (h.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 _)).prodMk h.snd
  exact extractRe.contDiff.contDiffAt.comp p
    (c.analyticAt.restrictScalars.contDiffAt.comp p insertCoords.contDiff.contDiffAt)

theorem flowRates_positive (g : InnerFlowWing J φ U w d r K B Bₗₗ Y) (rp : 0 < r)
    {p : Plane} (hp : p ∈ innerDomain U r) :
    0 < (flowRates J w r Y p).1 :=
  (show 0 < r^2/8 by positivity).trans_le (g.tangent p hp).1.1

theorem flowState_continuous (g : InnerFlowWing J φ U w d r K B Bₗₗ Y) :
    ContinuousOn (flowState w r Y) (innerDomain U r) := by
  unfold flowState innerPoint
  exact ((continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)).prodMk g.regular.continuousOn
    ).prodMk (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_snd))

/-- The continuous detuning variation has a genuine spatial derivative,
also when only the first joint jet of the selected flow is available. -/
structure FlowResponse {ρ : Radii} (J : Data ρ) (U : Uniform) (w : Wing) (r : ℝ)
    (Y : Plane → ℝ) : Prop where
  rate_cont : ContinuousOn (responseRate J w r Y) (innerDomain U r)
  force_cont : ContinuousOn (responseForcing J w r Y) (innerDomain U r)
  column_cont : ContinuousOn (responseColumn U r Y) (innerDomain U r)
  exact_variation : ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)),
    HasDerivWithinAt (fun s => responseColumn U r Y (s,L))
      (responseRate J w r Y (z,L)*responseColumn U r Y (z,L)+responseForcing J w r Y (z,L))
        (Icc 0 (U.δ/(2*r))) z

set_option maxHeartbeats 1000000 in
theorem actual_flow_variation {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    (valid : U.valid) (rp : 0 < r)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (domain : ∀ p ∈ innerDomain U r, coords (innerPoint w r Y p) (r^2) (r^2*p.2) ∈ disc ρ) :
    FlowResponse J U w r Y := by
  let D := innerDomain U r
  let I := Icc 0 (U.δ/(2*r))
  let Λ := Icc U.Llo U.Lhi
  let σ := outward w
  let state := flowState w r Y
  let rates := flowRates J w r Y
  let a := dividedFast J w r Y
  let c := heightRateColumn J w r Y
  let b := lambdaRateColumn J w r Y
  let p := responseColumn U r Y
  let α := responseRate J w r Y
  let β := responseForcing J w r Y
  let Q := fun q : Plane => σ*r^3*(rates q).2/(rates q).1
  let V := fun q => fderivWithin ℝ Y D q (0,1)
  let R := fun q => r^3*(α q*p q+β q)
  have uni := innerDomain_unique valid rp
  have st := flowState_continuous g
  have reg (q : Plane) (hq : q ∈ D) : ContDiffAt ℝ ω (physicalRates J) (state q) :=
    physical_rates_regular hn hj (domain q hq)
  have rr : ContinuousOn rates D := fun q hq => (reg q hq).continuousAt.comp_continuousWithinAt (st q hq)
  have dr : ContinuousOn (fun q => fderiv ℝ (physicalRates J) (state q)) D :=
    fun q hq => ((reg q hq).fderiv_right (m := 1) (by simp)).continuousAt.comp_continuousWithinAt (st q hq)
  have cc : ContinuousOn c D := dr.clm_apply continuousOn_const
  have bc : ContinuousOn b D := dr.clm_apply continuousOn_const
  have ac : ContinuousOn a D := rr.fst.div_const _
  have fast (q : Plane) (hq : q ∈ D) : 0 < (rates q).1 := flowRates_positive g rp hq
  have apo (q : Plane) (hq : q ∈ D) : 0 < a q := div_pos (fast q hq) (sq_pos_of_pos rp)
  have αc : ContinuousOn α D := by
    unfold α responseRate
    exact continuousOn_const.mul
      (((continuousOn_const.mul cc.snd).div ac (fun q hq => (apo q hq).ne')).sub
        (((rr.snd.div_const r).mul cc.fst).div (ac.pow 2) (fun q hq => (pow_pos (apo q hq) 2).ne')))
  have βc : ContinuousOn β D := by
    unfold β responseForcing
    exact continuousOn_const.mul
      ((bc.snd.div ac (fun q hq => (apo q hq).ne')).sub
        (((rr.snd.div_const r).mul (bc.fst.div_const r)).div (ac.pow 2) (fun q hq => (pow_pos (apo q hq) 2).ne')))
  have vc : ContinuousOn V D := (g.regular.continuousOn_fderivWithin uni (by norm_num)).clm_apply continuousOn_const
  have pc : ContinuousOn p D := vc.div_const _
  have rc : ContinuousOn R D := continuousOn_const.mul ((αc.mul pc).add βc)
  have xs (z : ℝ) (hz : z ∈ I) (L : ℝ) (hl : L ∈ Λ) :
      HasDerivWithinAt (fun s => Y (s,L)) (Q (z,L)) I z := by
    have ht := (g.tangent (z,L) ⟨hz,hl⟩).2
    have eq : fderivWithin ℝ Y D (z,L) (1,0) = Q (z,L) := by
      change fderivWithin ℝ Y D (z,L) (1,0)*(rates (z,L)).1 =
        (σ*r)*(r^2*(rates (z,L)).2) at ht
      apply (eq_div_iff (fast (z,L) ⟨hz,hl⟩).ne').mpr
      exact ht.trans (by ring)
    exact eq ▸ spatial_slice_derivative g.regular hz hl
  have ls (z : ℝ) (hz : z ∈ I) (L : ℝ) (hl : L ∈ Λ) :
      HasDerivWithinAt (fun l => Y (z,l)) (V (z,L)) Λ L :=
    detuning_slice_derivative g.regular hz hl
  have mixed (z : ℝ) (hz : z ∈ I) (L : ℝ) (hl : L ∈ Λ) :
      HasDerivWithinAt (fun l => Q (z,l)) (R (z,L)) Λ L := by
    let q := (z,L)
    let v := V q
    have qD : q ∈ D := ⟨hz,hl⟩
    have yy : HasDerivWithinAt (fun l => Y (z,l)) v Λ L := ls z hz L hl
    have stDer : HasDerivWithinAt (fun l => state (z,l)) (((0,v),(0,r^2)):Plane × Plane) Λ L := by
      have line : HasDerivWithinAt (fun l : ℝ => r^2*l) (r^2) Λ L := by
        simpa only [mul_one] using ((hasDerivAt_id' L).const_mul (r^2)).hasDerivWithinAt
      exact ((hasDerivWithinAt_const L Λ (σ*(r*z))).prodMk yy).prodMk
        ((hasDerivWithinAt_const L Λ (r^2)).prodMk line)
    have dR := ((reg q qD).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt L stDer
    have split : (fderiv ℝ (physicalRates J) (state q)) (((0,v),(0,r^2)):Plane × Plane) =
        v • c q+r^2 • b q := by
      rw [show (((0,v),(0,r^2)):Plane × Plane) = v • (((0,1),0):Plane × Plane)+r^2 • ((0,(0,1)):Plane × Plane) by
        ext <;> simp,map_add,map_smul]
      rw [map_smul]; rfl
    change HasDerivWithinAt (fun l => rates (z,l))
      (fderiv ℝ (physicalRates J) (state q) (((0,v),(0,r^2)):Plane × Plane)) Λ L at dR
    rw [split] at dR
    have gDer := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt L dR
    have fDer := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt L dR
    have dQ := ((gDer.div fDer (fast q qD).ne').const_mul (σ*r^3))
    have fneq := (fast q qD).ne'
    have eq : σ*r^3*
        (((v*(c q).2+r^2*(b q).2)*(rates q).1-
          (rates q).2*(v*(c q).1+r^2*(b q).1))/(rates q).1^2) = R q := by
      change σ*r^3*
        (((v*(c q).2+r^2*(b q).2)*(rates q).1-(rates q).2*(v*(c q).1+r^2*(b q).1))/(rates q).1^2) =
          r^3*(σ*(r*(c q).2/((rates q).1/r^2)-((rates q).2/r)*(c q).1/((rates q).1/r^2)^2)*(v/r^3)+
            σ*((b q).2/((rates q).1/r^2)-((rates q).2/r)*((b q).1/r)/((rates q).1/r^2)^2))
      field_simp [rp.ne',fneq]
      ring
    have dQ' : HasDerivWithinAt (fun l => Q (z,l))
        (σ*r^3*(((v*(c q).2+r^2*(b q).2)*(rates q).1-(rates q).2*(v*(c q).1+r^2*(b q).1))/(rates q).1^2)) Λ L := by
      change HasDerivWithinAt (fun l => σ*r^3*((rates (z,l)).2/(rates (z,l)).1))
        (σ*r^3*(((v*(c q).2+r^2*(b q).2)*(rates q).1-(rates q).2*(v*(c q).1+r^2*(b q).1))/(rates q).1^2)) Λ L at dQ
      have fEq : Q = fun p => σ*r^3*((rates p).2/(rates p).1) := by funext p; dsimp [Q]; ring
      rw [fEq]
      exact dQ
    exact eq ▸ dQ'
  refine ⟨αc,βc,pc,?_⟩
  intro L hl z hz
  have der := mixed_from_continuous_partial valid.2.1 xs ls mixed rc hz hl
  have scaled := der.div_const (r^3)
  have eq : R (z,L)/r^3 = α (z,L)*p (z,L)+β (z,L) := by
    dsimp [R]; field_simp [rp.ne']
  exact eq ▸ scaled

end
end RKPilot.SmallStep.CompactFold.FlowLimit
