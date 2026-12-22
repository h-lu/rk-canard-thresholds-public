module
public import RKPilot.GeneralTableau.DotMatchedPhysicalBox
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

def traceY (f : Selection) (w : Wing) (L u : ℝ) := f.u w (outward w*u) L

def tracePoint (f : Selection) (w : Wing) (L u : ℝ) : Plane := (outward w*u,traceY f w L u)

def traceSlope (U : Uniform) (f : Selection) (w : Wing) (L u : ℝ) :=
  derivWithin (traceY f w L) (Icc 0 U.δ) u

def traceRate (J : Data ρ) (w : Wing) (r L : ℝ) (f : Selection) (u : ℝ) : Plane :=
  vector J (r^2) (r^2*L) (tracePoint f w L u)

theorem trace_in_stage (valid : U.valid) (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 U.δ) :
    tracePoint f w L t ∈ U.stageRegion := by
  have e := (hf w).2.1 _ (Or.inr (outward_bridge w ht)) L hl
  rw [paste_on_bridge hf w (outward_bridge w ht) hl] at e
  exact valid.2.2.2.2.2.2.2 e

theorem trace_slope_read (valid : U.valid) (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 U.δ) :
    traceSlope U f w L t = derivWithin (f.u w · L) (bridge U.δ w) (outward w*t)*outward w := by
  have line : HasDerivWithinAt (fun v => outward w*v) (outward w) (Icc 0 U.δ) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (outward w)).hasDerivWithinAt
  have dif : DifferentiableWithinAt ℝ (f.u w · L) (bridge U.δ w) (outward w*t) :=
    ((((hf w).2.2.2 0 (by decide) 0 (by decide)).2 _ (outward_bridge w ht) L hl).2.1 (by decide))
  exact (dif.hasDerivWithinAt.comp t line (fun _ h => outward_bridge w h)).derivWithin
    (uniqueDiffOn_Icc valid.1 t ht)

theorem trace_tangent (valid : U.valid) (hf : flowOK U (φ J) J r f)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Ico 0 U.δ) :
    let V := traceRate J w r L f t
    outward w*V.2 = traceSlope U f w L t*V.1 ∧
    U.driftLo*r^2 ≤ V.1 ∧ V.1 ≤ U.driftHi*r^2 := by
  let x := outward w*t
  let I := collar U.δ w ∪ bridge U.δ w
  have hu : t ∈ Icc 0 U.δ := ⟨ht.1,ht.2.le⟩
  have hx := outward_bridge w hu
  have near : I =ᶠ[𝓝 x] bridge U.δ w := by
    have xn : |x| < U.δ := by
      unfold x; rw [abs_mul,outward_abs,one_mul,abs_of_nonneg ht.1]; exact ht.2
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds xn] with y hy
    obtain ⟨lo,hi⟩ := abs_lt.mp hy
    refine ⟨?_,Or.inr⟩
    rintro (hc|hb)
    · cases w <;> simp only [collar,bridge,mem_Icc] at hc ⊢ <;>
        constructor <;> linarith only [lo,hi,valid.1,hc.1,hc.2]
    · exact hb
  have D : derivWithin (f.paste U.δ w · L) I x = derivWithin (f.u w · L) (bridge U.δ w) x := by
    rw [derivWithin_congr_set near]
    exact derivWithin_congr (fun _ hy => paste_on_bridge hf.1 w hy hl) (paste_on_bridge hf.1 w hx hl)
  obtain ⟨tan,dr⟩ := hf.2 w x (Or.inr hx) L hl
  rw [D,paste_on_bridge hf.1 w hx hl] at tan
  rw [paste_on_bridge hf.1 w hx hl] at dr
  refine ⟨?_,dr⟩
  change outward w*(r^2*(parts J (r^2) (r^2*L) (x,f.u w x L)).2) =
    traceSlope U f w L t*(parts J (r^2) (r^2*L) (x,f.u w x L)).1
  rw [trace_slope_read valid hf.1 w hl hu,tan]
  unfold x
  ring


def traceTube (U : Uniform) : ℝ := 2*(U.driftHi+1+detuningWidth U)

def traceLoss (U : Uniform) (K : ℝ) : ℝ := K*(traceTube U+1+detuningWidth U)/U.driftLo

theorem traceLoss_nonneg (valid : U.valid) (k0 : 0 ≤ K) : 0 ≤ traceLoss U K := by
  have lo := valid.2.2.2.1
  have hi := valid.2.2.2.2.1
  have v := detuningWidth_nonneg U
  unfold traceLoss traceTube
  positivity

set_option maxHeartbeats 800000 in
theorem PhysicalBox.trace_lower (box : PhysicalBox Ω G U φ R b K) (hj : J ∈ G)
    (hr : r ∈ Ioc 0 R) (hf : flowOK U (φ J) J r f)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Ico 0 U.δ) :
    t/U.driftHi/4-traceLoss U K*r^2 ≤ traceSlope U f w L t := by
  let x := outward w*t
  let q := tracePoint f w L t
  let c : Plane := (x,φ J x)
  let Y := traceY f w L t
  let v := r^2
  let Λ := detuningWidth U
  let F := (parts J v (v*L) q).1
  let S := (parts J v (v*L) q).2
  let P := (parts J 0 0 c).2
  have valid := box.valid
  have lo := valid.2.2.2.1
  have hi := valid.2.2.2.2.1
  have bp := box.field.radius_pos
  have vp : 0 < v := sq_pos_of_pos hr.1
  have lp : 0 ≤ Λ := detuningWidth_nonneg U
  have kp := zero_le_one.trans box.field.bound_one
  have hu : t ∈ Icc 0 U.δ := ⟨ht.1,ht.2.le⟩
  have xn : |x| = t := by
    unfold x; rw [abs_mul,outward_abs,one_mul,abs_of_nonneg ht.1]
  have xc : x ∈ Icc (-2*U.δ) (2*U.δ) := by
    obtain ⟨a,d⟩ := abs_le.mp (xn.le.trans hu.2)
    exact ⟨by linarith only [a,valid.1],by linarith only [d,valid.1]⟩
  have qs := trace_in_stage valid hf.1 w hl hu
  have cs := valid.2.2.2.2.2.2.2 ((box.crit J hj).2.2 x xc).2
  have param := box.params r hr L hl _ qs
  have half : b/2 ≤ b := by linarith only [bp]
  have qb : ‖coords q v (v*L)‖ ≤ b :=
    coords_le ((box.stage _ qs).trans half) (by rw [abs_of_pos vp]; exact param.1.trans half)
      (param.2.trans half)
  have cb : ‖coords c 0 0‖ ≤ b :=
    coords_le ((box.stage _ cs).trans half) (by simpa using bp.le) (by simpa using bp.le)
  have dist : ‖coords q v (v*L)-coords c 0 0‖ ≤ |Y-φ J x|+v*(1+Λ) := by
    rw [coords_sub,sub_zero,sub_zero]
    apply coords_le
    · change ‖((x,Y):Plane)-(x,φ J x)‖ ≤ _
      rw [Prod.norm_def]
      change max |x-x| |Y-φ J x| ≤ _
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_pos vp]; nlinarith only [abs_nonneg (Y-φ J x),mul_nonneg vp.le lp]
    · rw [abs_mul,abs_of_pos vp]
      have wL : |L| ≤ Λ := detuning_le_width hl
      nlinarith only [abs_nonneg (Y-φ J x),mul_le_mul_of_nonneg_left wL vp.le,vp]
  obtain ⟨tan,drift⟩ := trace_tangent valid hf w hl ht
  change U.driftLo*v ≤ F ∧ F ≤ U.driftHi*v at drift
  have fp := (mul_pos lo vp).trans_le drift.1
  have h := (box.field.transverse J hj q c v 0 (v*L) 0 rfl qb cb).trans
    (mul_le_mul_of_nonneg_left dist (by norm_num : 0 ≤ (1/128:ℝ)))
  rw [((box.crit J hj).2.2 x xc).1,add_zero] at h
  change |(Y+F)-φ J x| ≤ _ at h
  have tri := abs_sub_le Y (Y+F) (φ J x)
  rw [show Y-(Y+F) = -F by ring,abs_neg,abs_of_pos fp] at tri
  have H : |Y-φ J x| ≤ traceTube U*v := by
    change |Y-φ J x| ≤ 2*(U.driftHi+1+Λ)*v
    nlinarith only [tri,h,drift.2,abs_nonneg (Y-φ J x),mul_nonneg vp.le (show 0 ≤ 1+Λ by positivity)]
  have slow := (norm_snd_le _).trans ((box.field.lipschitz J hj q c v 0 (v*L) 0 qb cb).trans
    (mul_le_mul_of_nonneg_left dist kp))
  let D := K*(traceTube U+1+Λ)
  have sdiff : |outward w*(S-P)| ≤ D*v := by
    rw [abs_mul,outward_abs,one_mul]
    exact slow.trans (by unfold D; linarith only [mul_le_mul_of_nonneg_left H kp])
  have ps : t/4 ≤ outward w*P := box.outward_slow J hj w t hu
  have low : t/4-D*v ≤ outward w*S := by linarith only [ps,(abs_le.mp sdiff).1]
  change outward w*(v*S) = traceSlope U f w L t*F at tan
  apply le_of_mul_le_mul_right _ fp
  rw [← tan,sub_mul]
  have ht' := mul_le_mul_of_nonneg_left drift.2 (show 0 ≤ t/U.driftHi/4 from
    div_nonneg (div_nonneg ht.1 hi.le) (by norm_num))
  rw [show t/U.driftHi/4*(U.driftHi*v)=v*(t/4) by field_simp] at ht'
  have hl' := mul_le_mul_of_nonneg_left drift.1 (mul_nonneg (traceLoss_nonneg valid kp) vp.le)
  rw [show traceLoss U K*v*(U.driftLo*v)=v*(D*v) by unfold D traceLoss Λ; field_simp] at hl'
  change t/U.driftHi/4*F-traceLoss U K*v*F ≤ _
  linarith only [ht',hl',mul_le_mul_of_nonneg_left low vp.le]



def columnLoss (U : Uniform) (K : ℝ) := 12*traceLoss U K+5*K

theorem columnLoss_nonneg (valid : U.valid) (k0 : 0 ≤ K) : 0 ≤ columnLoss U K := by
  have tl := traceLoss_nonneg valid k0
  unfold columnLoss
  positivity

/-- Exact same-abscissa normal column all the way to the overlap.
The only loss in the outward sign is of order r². -/
theorem PhysicalBox.trace_normal (box : PhysicalBox Ω G U φ R b K) (hj : J ∈ G)
    (hr : r ∈ Ioc 0 R) (r1 : r ≤ 1) (hf : flowOK U (φ J) J r f)
    (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Ico 0 U.δ) :
    let V := traceRate J w r L m t
    let p := traceSlope U f w L t
    ∃ a, outward w*V.2-p*V.1 = a*(traceY m w L t-traceY f w L t) ∧
      t/U.driftHi/2304-columnLoss U K*r^2 ≤ a ∧ |a| ≤ K+2*U.graphBound := by
  have v := box.valid
  have hi := v.2.2.2.2.1
  have bp := box.field.radius_pos
  have hu : t ∈ Icc 0 U.δ := ⟨ht.1,ht.2.le⟩
  have qs := trace_in_stage v hf.1 w hl hu
  have ps := trace_in_stage v hm w hl hu
  have par := box.params r hr L hl _ qs
  have half : b/2 ≤ b := by linarith only [bp]
  obtain ⟨fast,slow⟩ := fast_slow_pair_secants box.field hj (by norm_num)
    (par.1.trans half) (par.2.trans half) ((box.stage _ ps).trans half) ((box.stage _ qs).trans half)
  let V := traceRate J w r L m t
  let W := traceRate J w r L f t
  let d := traceY m w L t-traceY f w L t
  have fast' : |V.1-W.1+d| ≤ 1/128*|d| := by
    simp only [tracePoint,sub_self,abs_zero,mul_zero,zero_add] at fast
    exact fast
  have slow' : |outward w*V.2-outward w*W.2| ≤ r^2*K*|d| := by
    rw [← mul_sub,abs_mul,outward_abs,one_mul]
    change |r^2*_-r^2*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r),mul_assoc]
    have eq : ‖tracePoint m w L t-tracePoint f w L t‖ = |d| := by
      simp [tracePoint,Prod.norm_def,Real.norm_eq_abs,d]
    rw [eq] at slow
    exact mul_le_mul_of_nonneg_left slow (sq_nonneg r)
  have kp := zero_le_one.trans box.field.bound_one
  have ep := traceLoss_nonneg v kp
  have tr := div_nonneg ht.1 hi.le
  have r2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le r1
  obtain ⟨a,id,low,size⟩ := same_abscissa_normal (sq_pos_of_pos hr.1) r2 tr kp ep (m := traceY m w L t) (v := traceY f w L t) fast' slow'
    (trace_tangent v hf w hl ht).1 (by
      linarith only [box.trace_lower hj hr hf w hl ht,tr,mul_nonneg ep (sq_nonneg r),
        mul_nonneg kp (sq_nonneg r)])
  have p := ((admitted_bridge_slice hf.1 v v.2.2.1.le w hl).1 t hu).2
  exact ⟨a,id,low,size.trans (add_le_add (mul_le_of_le_one_left kp r2)
    (mul_le_mul_of_nonneg_left p (by norm_num)))⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
