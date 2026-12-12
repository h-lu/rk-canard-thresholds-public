module
public import RKPilot.GeneralTableau.AdmissionBridgeScaledJets
import all RKPilot.GeneralTableau.InnerProjectionJet

/-! The first detuning column on the uncentered divided bridge.
It is not enough to estimate it by O(h) on an O(1/r) interval:
the value and transverse second-variation estimates of the actual
step give O(h (u+r²)), where u is outward physical distance. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W : ℝ}

def detuningCost (A E M W width : ℝ) : ℝ :=
  2*(6*(A+M*(1+W))*(1+E)+E)/width + E*width

set_option maxHeartbeats 1600000 in
theorem raw_detuning_column (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M)
    (valid : U.valid) (_rp : 0<r) (hp : 0<h) (h1 : h≤1)
    (E0 : 0≤E) (A0 : 0≤A) (M0 : 0≤M) (W0 : 0≤W)
    (width : ∀ l∈Icc U.Llo U.Lhi, |l|≤W)
    {u v L : ℝ} (hu : u∈Ioc 0 U.δ) (hv : |v|≤A) (hl : L∈Icc U.Llo U.Lhi) :
    let V := fun s : BaseInput => dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h s)
    |fderiv ℝ V ((base w L u),v) ((0,1),0)| ≤
      detuningCost A E M W (U.Lhi-U.Llo)*h*(u+r^2) := by
  let x := outward w*u
  let I := Icc U.Llo U.Lhi
  let V := fun s : BaseInput => dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h s)
  let line := fun l : ℝ => (((x,l),v):BaseInput)
  let axis : BaseInput := ((0,1),0)
  let F := fun l => V (line l)-v
  let D := fun l => fderiv ℝ V (line l) axis
  let C := 6*(A+M*(1+W))*(1+E)+E
  have C0 : 0≤C := by dsimp [C]; positivity
  have hwidth : 0<U.Lhi-U.Llo := sub_pos.mpr valid.2.1
  have xa : |x|=u := by cases w <;> simp [x,outward,abs_of_pos hu.1]
  have nx : x≠0 := by intro eq; rw [eq,abs_zero] at xa; exact hu.1.ne xa
  have rect (l : ℝ) (hl : l∈I) : (x,l)∈chartRectangle U :=
    ⟨abs_le.mp ((xa.trans_le hu.2).trans (by linarith only [valid.1] : U.δ≤5*U.δ/2)),
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
  have value (l : ℝ) (hl : l∈I) : |F l|≤C*h*(u+r^2) := by
    let m := imbalance J φ (x,l) v
    obtain ⟨k,kb,eq⟩ := normal_rate ref w l hu
    have a : |v-collarGamma J φ (x,l)|≤A+M*(1+W) :=
      (abs_sub ..).trans (add_le_add hv ((ref.height _ _ (xa.trans_le hu.2) nx).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (width l hl)) M0)))
    have mp : |m|≤6*u*(A+M*(1+W)) := by
      have law := congrArg abs (eq v)
      change |w.sign*m|=|-(k*u)*(v-collarGamma J φ (x,l))| at law
      rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul,abs_mul,abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith only [kb.1]) hu.1.le)] at law
      rw [law]
      exact mul_le_mul (mul_le_mul_of_nonneg_right kb.2 hu.1.le) a (abs_nonneg _) (by linarith only [hu.1])
    have err := (raw.step (x,l) (xa.trans_le hu.2) hl v (hv.trans (by linarith))).normal
    change |F l-w.sign*h*m|≤E*h*(r^2+h*|m|) at err
    have tri := abs_sub_le (F l) (w.sign*h*m) 0
    rw [sub_zero,sub_zero,abs_mul,abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],
      one_mul,abs_of_pos hp] at tri
    have hb := mul_le_of_le_one_left (abs_nonneg m) h1
    have mb := hb.trans mp
    have cost : h*|m|+E*h*(r^2+h*|m|)≤C*h*(u+r^2) := by
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left mp hp.le,mul_le_mul_of_nonneg_left mb (mul_nonneg E0 hp.le),
        mul_nonneg (mul_nonneg hp.le E0) hu.1.le,
        mul_nonneg (show 0≤6*(A+M*(1+W))*(1+E)*h by positivity) (sq_nonneg r)]
    exact (tri.trans (add_le_add err le_rfl)).trans (by linarith only [cost])
  have reg (l : ℝ) (hl : l∈I) : ContDiffAt ℝ 2 V (line l) :=
    (raw.transverse _ (rect l hl) v (hv.trans (by linarith))).normal_regular
  have dl (l : ℝ) : HasDerivAt line axis l :=
    ((hasDerivAt_const l x).prodMk (hasDerivAt_id' l)).prodMk (hasDerivAt_const l v)
  have df (l : ℝ) (hl : l∈I) : HasDerivAt F (D l) l :=
    (((reg l hl).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (dl l)).sub_const v
  have dd (l : ℝ) (hl : l∈I) : HasDerivAt D (secondVariation V (line l) axis axis) l := by
    have reg' := (reg l hl).fderiv_right (m := 1) (by norm_num)
    have e := (reg'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt l (dl l)
    rw [SecondVariation.apply_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ axis).hasFDerivAt.comp_hasDerivAt l e
  have second (l : ℝ) (hl : l∈I) : |deriv D l|≤E*h*r^2 := by
    rw [(dd l hl).deriv]
    have a : ‖axis‖≤1 := by norm_num [axis,Prod.norm_def]
    have s := (raw.transverse _ (rect l hl) v (hv.trans (by linarith))).bounds axis axis a a rfl
    simpa only [axis,abs_zero,zero_add] using s.2
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope F valid.2.1 (fun l hl => (df l hl).continuousAt.continuousWithinAt)
    (fun l hl => (df l ⟨hl.1.le,hl.2.le⟩).differentiableAt.differentiableWithinAt)
  have hc' : c∈I := ⟨hc.1.le,hc.2.le⟩
  have cv : |D c|≤2*C*h*(u+r^2)/(U.Lhi-U.Llo) := by
    rw [← (df c hc').deriv,eq,abs_div,abs_of_pos hwidth,div_le_div_iff_of_pos_right hwidth]
    have b := value U.Llo ⟨le_rfl,valid.2.1.le⟩
    have e := value U.Lhi ⟨valid.2.1.le,le_rfl⟩
    exact (abs_sub ..).trans (by linarith only [b,e])
  have lip := (convex_Icc U.Llo U.Lhi).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := D) (fun l hl => (dd l hl).differentiableAt) second hc' hl
  have dis : |L-c|≤U.Lhi-U.Llo := abs_le.mpr ⟨by linarith only [hl.1,hc.2],
    by linarith only [hl.2,hc.1]⟩
  have cb := lip.trans (mul_le_mul_of_nonneg_left dis (mul_nonneg (mul_nonneg E0 hp.le) (sq_nonneg r)))
  change |D L-D c|≤E*h*r^2*(U.Lhi-U.Llo) at cb
  have est := norm_le_norm_sub_add (D L) (D c)
  simp only [Real.norm_eq_abs] at est
  change |D L|≤_ 
  dsimp only [detuningCost]
  change |D L|≤(2*C/(U.Lhi-U.Llo)+E*(U.Lhi-U.Llo))*h*(u+r^2)
  nlinarith only [est,cb,cv,mul_nonneg (mul_nonneg (mul_nonneg E0 hwidth.le) hp.le) hu.1.le,
    show 2*C*h*(u+r^2)/(U.Lhi-U.Llo) = (2*C/(U.Lhi-U.Llo))*h*(u+r^2) by ring]

/-- The fixed L and fixed height columns in the scaled map have their
normal signs from the exact physical step, not from a limiting field. -/
theorem scaled_normal_columns (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M) (valid : U.valid)
    (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h6 : h≤1/6) (E1 : 1≤E)
    (A0 : 0≤A) (M0 : 0≤M) (W0 : 0≤W) {K : ℝ} (K0 : 0≤K)
    (small : 18*E*h≤1/4)
    (width : ∀ l∈Icc U.Llo U.Lhi, |l|≤W)
    {u v L : ℝ} (hu : 0<u) (u1 : u≤1) (room : u+r≤U.δ)
    (hv : |v|≤A) (hl : L∈Icc U.Llo U.Lhi)
    (height : |v-collarGamma J φ (base w L u)|≤K*r)
    (tube : |v-collarGamma J φ (base w L u)|≤1)
    (reg : ContDiffAt ℝ ω (bridgeNormal T J φ w d r h) ((u/r,L),v)) :
    let q := (((u/r,L),v):BaseInput)
    let V := bridgeNormal T J φ w d r h
    (∀ t : ℝ, |fderiv ℝ V q (0,t)|≤(1-h*u/4+
      projectionConstant E (M*(1+W)) K*h*r^2)*|t|) ∧
    |fderiv ℝ V q ((0,1),0)|≤detuningCost A E M W (U.Lhi-U.Llo)*(h*r)*(1+u/r) := by
  let q : BaseInput := ((u/r,L),v)
  let V := bridgeNormal T J φ w d r h
  let P := projectionConstant E (M*(1+W)) K
  have f := physical_jet raw ref M0 K0 E1 rp hp h6 small hl hu u1 room hv height tube
  let line := fun a : Plane => (((a.1/r,L),a.2):BaseInput)
  have lr : HasFDerivAt line (((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (0 : Plane→L[ℝ] ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (u,v) := by
    have a : HasFDerivAt (fun p : Plane => p.1/r) (r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (u,v) := by
      have eq : (fun p : Plane => p.1/r)=((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ : Plane→L[ℝ] ℝ):Plane→ℝ) := by
        funext p; change p.1/r=r⁻¹*p.1; rw [div_eq_inv_mul]
      rw [eq]
      exact (r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ : Plane→L[ℝ] ℝ).hasFDerivAt
    exact (a.prodMk (hasFDerivAt_const L (u,v))).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have eq : V ∘ line = fun a => (image T J φ w d (r^2) h L a).2 := by
    funext a
    change dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h (bridgeInput w r (line a))) = _
    have s : bridgeInput w r (line a)=(base w L a.1,a.2) := by
      rw [bridgeInput_apply]
      apply Prod.ext
      · apply Prod.ext
        · simp only [line,base]
          field_simp [rp.ne']
        · rfl
      · rfl
    rw [s]
    rfl
  have dr := (reg.differentiableAt (by simp)).hasFDerivAt.comp (u,v) lr
  have col : fderiv ℝ V q (0,1) = (fderiv ℝ (image T J φ w d (r^2) h L) (u,v) (0,1)).2 := by
    have a := congrArg (fun A : Plane→L[ℝ] ℝ => A (0,1)) (dr.unique (eq.symm ▸ f.regular.hasFDerivAt.snd))
    have dir : (((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : Plane→L[ℝ] ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0,1) = ((0,1):BaseInput) := by ext <;> simp
    change fderiv ℝ V q ((((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : Plane→L[ℝ] ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0,1)) = _ at a
    rw [dir] at a
    exact a
  have normV : |fderiv ℝ V q (0,1)|≤1-h*u/4+P*h*r^2 := by
    rw [col]
    have a : projectionConstant E (M*(1+|L|)) K≤P := by dsimp [P,projectionConstant]; gcongr; exact width L hl
    exact f.normal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a hp.le) (sq_nonneg r)))
  constructor
  · intro t
    rw [show ((0,t):BaseInput)=t • ((0,1):BaseInput) by ext <;> simp,map_smul]
    change |t*fderiv ℝ V q (0,1)|≤_
    rw [abs_mul,mul_comm |t|]
    exact mul_le_mul_of_nonneg_right normV (abs_nonneg t)
  · let Z := fun s : BaseInput => dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h s)
    let s := (base w L u,v)
    have b : bridgeInput w r q=s := by
      rw [bridgeInput_apply]
      apply Prod.ext
      · apply Prod.ext
        · change outward w*r*(u/r)=outward w*u; field_simp [rp.ne']
        · rfl
      · rfl
    have rect : s.1∈chartRectangle U := by
      have x : |outward w*u|=u := by cases w <;> simp [outward,abs_of_pos hu]
      refine ⟨abs_le.mp (x.trans_le (by linarith only [room,rp,valid.1])),?_⟩
      change L∈Icc (U.Llo-1) (U.Lhi+1)
      exact ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    have zreg : DifferentiableAt ℝ Z s :=
      (raw.transverse s.1 rect v (hv.trans (by linarith))).normal_regular.differentiableAt (by decide)
    have der := (b.symm ▸ zreg.hasFDerivAt).comp q (bridgeInput w r).hasFDerivAt
    have id : fderiv ℝ V q ((0,1),0)=fderiv ℝ Z s ((0,1),0) := by
      have e := congrArg (fun A : BaseInput→L[ℝ] ℝ => A ((0,1),0)) der.fderiv
      change fderiv ℝ V q ((0,1),0)=fderiv ℝ Z (bridgeInput w r q) (bridgeInput w r ((0,1),0)) at e
      rw [b,show bridgeInput w r ((0,1),0)=((0,1),0) by rw [bridgeInput_apply,mul_zero]] at e
      exact e
    rw [id]
    have c := raw_detuning_column raw ref valid rp hp (h6.trans (by norm_num)) (zero_le_one.trans E1)
      A0 M0 W0 width ⟨hu,by linarith only [room,rp]⟩ hv hl
    let D := detuningCost A E M W (U.Lhi-U.Llo)
    have D0 : 0≤D := by dsimp [D,detuningCost]; have := sub_pos.mpr valid.2.1; positivity
    have e : D*h*(u+r^2)≤D*(h*r)*(1+u/r) := by
      have rr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
      calc
        _≤D*h*(u+r) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg D0 hp.le)
        _=_ := by field_simp [rp.ne']; ring
    exact c.trans e

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
