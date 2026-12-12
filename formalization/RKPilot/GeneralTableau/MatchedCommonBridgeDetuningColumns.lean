module
public import RKPilot.GeneralTableau.MatchedCommonSelectedCenterGerm
public import RKPilot.GeneralTableau.BridgeHorizontalDetuning
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.MatchedCommonBridgeLaunchSlope
import all RKPilot.GeneralTableau.MatchedCommonBridgeJointJet

/-! R26. Detuning variations of the genuine physical RK selector.
Keep the parameter `L` free in the original physical stage ball. In
the canonical field its explicit forcing is of size ν², not ν.
The result is independent of the chosen graph and does not replace
the physical stage selector by an approximate step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {w : Wing}
  {d ν h B K W L : ℝ}

/-- Only the detuning is changed in the field at fixed physical position. -/
theorem canonical_field_detuning_difference (ν l k : ℝ) (p : Plane) :
    ‖vector (canonicalDatum ρ) ν (ν*l) p-vector (canonicalDatum ρ) ν (ν*k) p‖ =
      ν^2*|l-k| := by
  rw [canonical_vector,canonical_vector]
  change max |p.1^2-p.2-(p.1^2-p.2)| |ν*(p.1-ν*l)-ν*(p.1-ν*k)| = _
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  rw [show ν*(p.1-ν*l)-ν*(p.1-ν*k) = -(ν^2)*(l-k) by ring,
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ν)]

private theorem frame_norm (w : Wing) (p q : Plane) :
    ‖frame w p-frame w q‖=‖p-q‖ := by
  cases w with
  | attracting =>
    simp only [frame,OverlapOrbit.radius,outward,neg_one_mul,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    rw [show (-p.1)-(-q.1)= -(p.1-q.1) by ring,abs_neg]
  | repelling => simp [frame,OverlapOrbit.radius,outward,Prod.norm_def]

private theorem frame_norm_single (w : Wing) (p : Plane) : ‖frame w p‖=‖p‖ := by
  simpa [frame,OverlapOrbit.radius] using frame_norm w p 0

/-- Comparison of the two simultaneous stage solves, with the same
physical input and parameter-dependent canonical vector fields.
No division by the fast velocity, or by r, occurs. -/
theorem canonical_physical_detuning_secant {p : Plane} {l k : ℝ}
    (dp : 0<d) (hp : 0≤h) (B1 : 1≤B) (K1 : 1≤K)
    (small : h*B*K≤1/2) (stay : h*B*K≤d/4)
    (row : A06.RowBound (oriented T w).1 B)
    (wt : ∑ i, |(oriented T w).2.1 i|≤B)
    (bd : ∀ l, |l|≤W → ∀ q : Plane, ‖q‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*l) q‖≤K)
    (lip : ∀ l, |l|≤W → ∀ p q : Plane, ‖p‖≤d → ‖q‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*l) p-vector (canonicalDatum ρ) ν (ν*l) q‖≤K*‖p-q‖)
    (pl : |l|≤W) (pk : |k|≤W) (room : ‖p‖≤d/2) :
    ‖advance T (canonicalDatum ρ) d ν h l w p-advance T (canonicalDatum ρ) d ν h k w p‖
      ≤2*h*B*ν^2*|l-k| := by
  let T' := oriented T w
  let V := fun l=>vector (canonicalDatum ρ) ν (ν*l)
  let τ := w.sign*h
  let s := fun l=>boxStages T' (V l) d τ p
  have τabs : |τ|=h := by
    rw [show τ=w.sign*h from rfl,abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],
      one_mul,abs_of_nonneg hp]
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  have rows (a : ℝ) (ha : |a|≤W) : ‖s a‖≤d ∧ Stages T'.1 (V a) τ p (s a) := by
    obtain ⟨z⟩ := stage_path T' (V a) dp hp B1 K1 row small stay (bd a ha) (lip a ha) p room
    have time : |τ|≤h := τabs.le
    rw [show s a=z.stages τ from boxStages_path z time]
    exact ⟨(z.inside τ time).le,z.rows τ time⟩
  let e := ‖s l-s k‖
  let f := ν^2*|l-k|
  have e0 : 0≤e := norm_nonneg _
  have f0 : 0≤f := by dsimp [f]; positivity
  have tr (i : Fin n) : ‖V l (s l i)-V k (s k i)‖≤K*e+f := by
    have a := norm_sub_le_norm_sub_add_norm_sub (V l (s l i)) (V l (s k i)) (V k (s k i))
    have b := lip l pl _ _ ((norm_le_pi_norm _ i).trans (rows l pl).1)
      ((norm_le_pi_norm _ i).trans (rows k pk).1)
    have c := mul_le_mul_of_nonneg_left (norm_le_pi_norm (s l-s k) i) K0
    change K*‖s l i-s k i‖≤K*e at c
    have q : ‖V l (s k i)-V k (s k i)‖=f := canonical_field_detuning_difference ν l k _
    rw [q] at a
    linarith only [a,b,c]
  have ef : e≤h*B*(K*e+f) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖s l i-s k i‖≤_
    rw [(rows l pl).2 i,(rows k pk).2 i,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
      ←Finset.sum_sub_distrib]
    simp_rw [←smul_sub]
    rw [τabs]
    exact (mul_le_mul_of_nonneg_left
      (weighted_sum _ _ (row i) (by positivity : 0≤K*e+f) tr) hp).trans_eq (by ring)
  have eb : e≤2*h*B*f := by
    nlinarith only [ef,mul_le_mul_of_nonneg_right small e0]
  have bb : K*e+f≤2*f := by
    nlinarith only [mul_le_mul_of_nonneg_left eb K0,mul_le_mul_of_nonneg_right small f0]
  change ‖stepOutput T'.2.1 (V l) τ p (s l)-stepOutput T'.2.1 (V k) τ p (s k)‖≤_
  simp only [stepOutput,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,τabs,
    ←Finset.sum_sub_distrib]
  calc
    _≤h*(B*(K*e+f)) := mul_le_mul_of_nonneg_left (weighted_sum _ _ wt (by positivity) tr) hp
    _≤h*(B*(2*f)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bb B0) hp
    _=_ := by unfold f; ring

/-- Parameter column and the horizontal part of the vertical column,
in the actual oriented *physical* graph chart. These estimates will
be combined with the already proved divided-coordinate normal loss. -/
def BridgeParameterColumns {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (d r h C : ℝ) : Prop :=
  ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane, ‖p‖<d/2 →
    DifferentiableAt ℝ (cell T (canonicalDatum ρ) w d (r^2) h) (p,L) →
    let A := fderiv ℝ (cell T (canonicalDatum ρ) w d (r^2) h) (p,L)
    ‖A (0,1)‖≤C*h*r^4 ∧ |(A ((0,1),0)).1|≤C*h

set_option maxHeartbeats 3000000 in
theorem physical_parameter_columns {p : Plane}
    (dp : 0<d) (hp : 0≤h) (B1 : 1≤B) (K1 : 1≤K)
    (small : h*B*K≤1/2) (stay : h*B*K≤d/4)
    (row : A06.RowBound (oriented T w).1 B)
    (wt : ∑ i, |(oriented T w).2.1 i|≤B)
    (bd : ∀ l, |l|≤W → ∀ q : Plane, ‖q‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*l) q‖≤K)
    (lip : ∀ l, |l|≤W → ∀ p q : Plane, ‖p‖≤d → ‖q‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*l) p-vector (canonicalDatum ρ) ν (ν*l) q‖≤K*‖p-q‖)
    (pL : |L|<W) (room : ‖p‖<d/2)
    (reg : DifferentiableAt ℝ (cell T (canonicalDatum ρ) w d ν h) (p,L)) :
    let A := fderiv ℝ (cell T (canonicalDatum ρ) w d ν h) (p,L)
    ‖A (0,1)‖≤2*B*h*ν^2 ∧ |(A ((0,1),0)).1|≤2*B*K*h := by
  let F := cell T (canonicalDatum ρ) w d ν h
  let A := fderiv ℝ F (p,L)
  let q := frame w p
  have qroom : ‖q‖≤d/2 := (frame_norm_single w p).trans_le room.le
  let line := fun l : ℝ=>F (p,l)
  have dl : HasDerivAt line (A (0,1)) L :=
    reg.hasFDerivAt.comp_hasDerivAt L ((hasDerivAt_const L p).prodMk (hasDerivAt_id' L))
  have ll (l k : ℝ) (hl : l∈Icc (-W) W) (hk : k∈Icc (-W) W) :
      ‖line l-line k‖≤2*B*h*ν^2*‖l-k‖ := by
    change ‖frame w (advance T (canonicalDatum ρ) d ν h l w q)-
      frame w (advance T (canonicalDatum ρ) d ν h k w q)‖≤_
    rw [frame_norm,Real.norm_eq_abs]
    exact (canonical_physical_detuning_secant dp hp B1 K1 small stay row wt bd lip
      (abs_le.mpr hl) (abs_le.mpr hk) qroom).trans_eq (by ring)
  have near : Icc (-W) W∈𝓝 L :=
    mem_of_superset (isOpen_Ioo.mem_nhds (abs_lt.mp pL)) Ioo_subset_Icc_self
  let C : NNReal := ⟨2*B*h*ν^2,by positivity⟩
  have ls : LipschitzOnWith C line (Icc (-W) W) := LipschitzOnWith.of_dist_le_mul (by
    intro l hl k hk; rw [dist_eq_norm,dist_eq_norm]; exact ll l k hl hk)
  have ld := norm_fderiv_le_of_lipschitzOn ℝ near ls
  rw [←norm_deriv_eq_norm_fderiv,dl.deriv] at ld
  refine ⟨ld,?_⟩
  let I := closedBall (0:Plane) (d/2)
  let inc := fun z : Plane=>F (z,L)-z
  let V := vector (canonicalDatum ρ) ν (ν*L)
  let τ := w.sign*h
  have τabs : |τ|=h := by
    rw [show τ=w.sign*h from rfl,abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],
      one_mul,abs_of_nonneg hp]
  let s := fun z=>boxStages (oriented T w) V d τ (frame w z)
  have rows (z : Plane) (hz : z∈I) :
      ‖s z‖≤d ∧ Stages (oriented T w).1 V τ (frame w z) (s z) := by
    have hz' : ‖frame w z‖≤d/2 := by
      rw [frame_norm_single]; simpa [I] using hz
    obtain ⟨path⟩ := stage_path (oriented T w) V dp hp B1 K1 row small stay (bd L pL.le) (lip L pL.le) _ hz'
    have tt : |τ|≤h := τabs.le
    rw [show s z=path.stages τ from boxStages_path path tt]
    exact ⟨(path.inside τ tt).le,path.rows τ tt⟩
  have lin (z v : Plane) :
      frame w (z-v)=frame w z-frame w v := by
    cases w <;> ext <;> simp [frame,OverlapOrbit.radius,outward,sub_eq_add_neg,add_comm]
  have flip (z : Plane) : frame w (frame w z)=z := by cases w <;> simp [frame,OverlapOrbit.radius,outward]
  have il (z v : Plane) (hz : z∈I) (hv : v∈I) :
      ‖inc z-inc v‖≤2*h*B*K*‖z-v‖ := by
    have a := increment_secant (rows z hz).1 (rows v hv).1 (rows z hz).2 (rows v hv).2
      (zero_le_one.trans K1) row wt (lip L pL.le) (by rw [τabs]; exact small)
    rw [τabs,frame_norm] at a
    let y := advance T (canonicalDatum ρ) d ν h L w
    have eq : inc z-inc v=frame w ((y (frame w z)-frame w z)-(y (frame w v)-frame w v)) := by
      rw [lin,lin,lin,flip,flip]
      rfl
    rw [eq,frame_norm_single]
    exact a
  let D : NNReal := ⟨2*h*B*K,by positivity⟩
  have li : LipschitzOnWith D inc I := LipschitzOnWith.of_dist_le_mul (by
    intro z hz v hv; rw [dist_eq_norm,dist_eq_norm]; exact il z v hz hv)
  have inear : I∈𝓝 p :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr room)) ball_subset_closedBall
  have op := norm_fderiv_le_of_lipschitzOn ℝ inear li
  let v : Plane := (0,1)
  have dv : HasDerivAt (fun t : ℝ=>(p.1,t)) v p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have dx : HasDerivAt (fun t : ℝ=>F ((p.1,t),L)) (A (v,0)) p.2 :=
    reg.hasFDerivAt.comp_hasDerivAt_of_eq p.2 (dv.prodMk (hasDerivAt_const p.2 L)) rfl
  have ireg : DifferentiableAt ℝ inc p :=
    (reg.comp p (f := fun z : Plane=>(z,L)) (differentiableAt_id.prodMk (differentiableAt_const L))).sub differentiableAt_id
  have di : HasDerivAt (fun t=>inc (p.1,t)) (A (v,0)-v) p.2 := dx.sub dv
  have iden := ((ireg.hasFDerivAt.comp_hasDerivAt p.2 dv).unique di)
  have vv : ‖v‖=1 := by norm_num [v,Prod.norm_def]
  have b := (ContinuousLinearMap.le_opNorm (fderiv ℝ inc p) v).trans
    (mul_le_mul_of_nonneg_right op (norm_nonneg v))
  rw [iden,vv,mul_one] at b
  have bx := (norm_fst_le (A (v,0)-v)).trans b
  change |(A ((0,1),0)).1-0|≤_ at bx
  change |(A ((0,1),0)).1-0|≤2*h*B*K at bx
  simpa only [sub_zero,show (2:ℝ)*h*B*K=2*B*K*h by ring] using bx

/-- Uniformity over the original family, the two signed physical
tables and the whole closed detuning interval. The open stage germ
used for the derivative includes both detuning faces. -/
theorem uniform_physical_parameter_columns {ρ : Radii} (F : Family) (U : Uniform)
    {d : ℝ} (dp : 0<d) :
    ∃ H>0, ∃ C>0, H≤1 ∧
      ∀ r∈Ioc 0 (1:ℝ), ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        BridgeParameterColumns (ρ:=ρ) (F.atParam θ) U d r h C := by
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  obtain ⟨K,K1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨B,B1,tables⟩ := family_cubic_bounds F
  let H := min 1 (min (1/(2*B*K)) (d/(4*B*K)))
  have Hp : 0<H := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨H,Hp,2*B*K,by positivity,min_le_left ..,?_⟩
  intro r hr h hh θ w L hl p room reg
  have pL : |L|<W := by
    apply abs_lt.mpr
    constructor <;> dsimp [W] <;>
      linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have small : h*B*K≤1/2 := by
    have b := (le_div_iff₀ (show 0<2*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_left ..) : H≤1/(2*B*K)))
    linarith only [b]
  have stay : h*B*K≤d/4 := by
    have b := (le_div_iff₀ (show 0<4*B*K by positivity)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_right ..) : H≤d/(4*B*K)))
    linarith only [b]
  let T := F.atParam θ
  obtain ⟨_,row₀,wt₀,_,row₁,_,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 B := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤B := by cases w <;> exact wt₀
  have ν1 : r^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hr.1.le hr.2⟩
  have bd (l : ℝ) (hl : |l|≤W) (p : Plane) (hp : ‖p‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*l) p‖≤K := (phys (r^2) ν1 l hl p hp).value
  have lip (l : ℝ) (hl : |l|≤W) (p q : Plane) (hp : ‖p‖≤d) (hq : ‖q‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*l) p-vector (canonicalDatum ρ) (r^2) (r^2*l) q‖≤K*‖p-q‖ :=
    (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(phys (r^2) ν1 l hl x (by simpa using hx)).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (phys (r^2) ν1 l hl x (by simpa using hx)).bound 1 (by decide))
      (show q∈closedBall 0 d by simpa using hq) (show p∈closedBall 0 d by simpa using hp)
  have hp := hh.1
  have Bp := zero_lt_one.trans_le B1
  obtain ⟨a,b⟩ := physical_parameter_columns dp hh.1.le B1 K1 small stay row wt bd lip pL room reg
  refine ⟨a.trans ?_,b⟩
  calc
    2*B*h*(r^2)^2=2*B*h*r^4 := by ring
    _≤2*B*K*h*r^4 := by nlinarith only [mul_le_mul_of_nonneg_right K1 (show 0≤2*B*h*r^4 by positivity)]

/-- Differentiate the genuine reference tangency with respect to L
at fixed physical abscissa. In particular the parameter column has
a small source ν, rather than an order-one forcing. -/
theorem detuning_differentiated_canonical_tangency {ν : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (reg : ContDiff ℝ 2 Sf)
    (tang : ∀ᶠ p in 𝓝 z, p.1-ν*p.2+2*p.1*Sf p+ν*Sf p*axisPartial (1,0) Sf p=0) :
    -ν+2*z.1*axisPartial (0,1) Sf z+
      ν*axisPartial (0,1) Sf z*axisPartial (1,0) Sf z+
      ν*Sf z*axisPartial (0,1) (axisPartial (1,0) Sf) z=0 := by
  let Sx := axisPartial (1,0) Sf
  have rx : ContDiff ℝ 1 Sx := (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp (reg.fderiv_right (by decide))
  have dl : HasDerivAt (fun l : ℝ=>(z.1,l)) ((0,1):Plane) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have ds := (reg.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt z.2 dl
  have dx := (rx.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt z.2 dl
  let f := fun l : ℝ=>z.1-ν*l+2*z.1*Sf (z.1,l)+ν*Sf (z.1,l)*Sx (z.1,l)
  have near : f=ᶠ[𝓝 z.2] fun _=>0 := by
    exact dl.continuousAt.tendsto.eventually tang
  have d0 : HasDerivAt f 0 z.2 := (hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq near
  have d := (((hasDerivAt_id' z.2).const_mul ν).const_sub z.1 |>.add (ds.const_mul (2*z.1))).add
    ((ds.const_mul ν).mul dx)
  have e : HasDerivAt f
      (-ν+2*z.1*axisPartial (0,1) Sf z+
        ν*axisPartial (0,1) Sf z*Sx z+ν*Sf z*axisPartial (0,1) Sx z) z.2 := by
    convert d using 1
    · rfl
    · unfold axisPartial
      change -ν+2*z.1*fderiv ℝ Sf z (0,1)+ν*fderiv ℝ Sf z (0,1)*Sx z+
        ν*Sf z*fderiv ℝ Sx z (0,1) =
        -(ν*1)+(2*z.1)*fderiv ℝ Sf z (0,1)+
          (ν*fderiv ℝ Sf z (0,1)*Sx z+ν*Sf z*fderiv ℝ Sx z (0,1))
      ring
  exact e.unique d0

def bridgeReferenceDetuningBudget (δ A B : ℝ) : ℝ := (1+B^2+A*B)/δ

/-- The actual completed flow reference has a small L column throughout
the same outer collar, including the parameter and spatial faces. -/
theorem canonical_reference_launch_detuning {ρ : Radii} {F : Family} {U : Uniform}
    {φ : ℝ→ℝ} {w : Wing} {r d B m : ℝ} {old : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (B0 : 0≤B) (mp : 0<m)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old Sf)
    (buf : CompletionBuffer U w m) {z : Plane}
    (hz : z∈collar U.δ w×ˢ Icc U.Llo U.Lhi) :
    |axisPartial (0,1) Sf z|≤bridgeReferenceDetuningBudget U.δ old.strip B*r^2 := by
  have near : ∀ᶠ p in 𝓝 z, p∈buf.core :=
    buf.core_open.mem_nhds (buf.core_collar hz)
  have tang : ∀ᶠ p in 𝓝 z, p.1-r^2*p.2+2*p.1*Sf p+r^2*Sf p*axisPartial (1,0) Sf p=0 := by
    filter_upwards [near] with p hp
    have one : buf.χ₀ p=1 := buf.core_one p hp
    have chi := buf.buffer p (by rw [one]; norm_num) p (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
    exact canonical_reference_buffer_tangent valid rp curve ref
      ((old.cut w).plateau p (buf.support₁ p (by rw [chi]; norm_num)).1)
  have hx : U.δ/2≤|z.1| := by
    cases w <;> have c := hz.1 <;> simp only [collar,mem_Icc] at c <;>
      linarith only [c.1,c.2,le_abs_self z.1,neg_abs_le z.1]
  have j : boundedJointJet 2 B Sf :=
    ⟨ref.joint.1.of_le (by decide),fun p k hk=>ref.joint.2 p k (by omega)⟩
  have xd : ‖((1,0):Plane)‖≤1 := by norm_num [Prod.norm_def]
  have ld : ‖((0,1):Plane)‖≤1 := by norm_num [Prod.norm_def]
  have jx := axis_partial_jet (n:=1) xd j
  have jl := axis_partial_jet (n:=1) ld j
  have jxl := axis_partial_jet (n:=0) ld jx
  let a := axisPartial (0,1) Sf z
  let b := axisPartial (1,0) Sf z
  let c := axisPartial (0,1) (axisPartial (1,0) Sf) z
  have aa : |a|≤B := by simpa [a,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jl.2 z 0 (by decide)
  have bb : |b|≤B := by simpa [b,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jx.2 z 0 (by decide)
  have cc : |c|≤B := by simpa [c,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jxl.2 z 0 (by decide)
  have eq := detuning_differentiated_canonical_tangency j.1 tang
  change -r^2+2*z.1*a+r^2*a*b+r^2*Sf z*c=0 at eq
  have rewrite : 2*z.1*a=r^2*(1-a*b-Sf z*c) := by linear_combination eq
  have ab := congrArg abs rewrite
  rw [abs_mul (2*z.1),abs_mul (2:ℝ),show |(2:ℝ)|=2 by norm_num,abs_mul (r^2),
    abs_of_nonneg (sq_nonneg r)] at ab
  have p := abs_sub (1-a*b) (Sf z*c)
  have q := abs_sub (1:ℝ) (a*b)
  rw [abs_mul (Sf z)] at p
  rw [abs_mul a,abs_one] at q
  have pa := mul_le_mul aa bb (abs_nonneg _) B0
  have pb := mul_le_mul (ref.strip z) cc (abs_nonneg _) (zero_le_one.trans old.strip_one)
  have t : |1-a*b-Sf z*c|≤1+B^2+old.strip*B := by nlinarith only [p,q,pa,pb]
  have m := mul_le_mul_of_nonneg_right hx (abs_nonneg a)
  have u := mul_le_mul_of_nonneg_left t (sq_nonneg r)
  change |a|≤bridgeReferenceDetuningBudget U.δ old.strip B*r^2
  unfold bridgeReferenceDetuningBudget
  rw [div_mul_eq_mul_div,le_div_iff₀ valid.1]
  nlinarith only [ab,m,u]

/-- Stable entrance detuning column of the actual corrected fixed
graph. R25's true first joint jet (or R18's first jet) supplies the
error, and the characteristic correction supplies its own column. -/
theorem corrected_bridge_launch_detuning {ν h K M C : ℝ} {Sf V S : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (h0 : 0≤h) (h1 : h≤1) (M0 : 0≤M) (C0 : 0≤C)
    (sfReg : DifferentiableAt ℝ Sf z)
    (vjet : boundedJointJet 4 M V)
    (sfSlope : |axisPartial (0,1) Sf z|≤K*ν)
    (err : FiniteJetBound 1 (C*h^3*ν) (fun z=>S z-correctedReferenceGraph Sf V ν h z) z) :
    |axisPartial (0,1) S z|≤(K+M+C)*ν := by
  let E := fun z=>S z-correctedReferenceGraph Sf V ν h z
  let a : Plane := (0,1)
  have na : ‖a‖=1 := by norm_num [a,Prod.norm_def]
  have de : HasFDerivAt S (fderiv ℝ E z+fderiv ℝ Sf z+(ν*h^2) • fderiv ℝ V z) z := by
    have eq : S=fun u=>E u+Sf u+(ν*h^2)*V u := by
      funext u; unfold E correctedReferenceGraph; ring
    have d := ((err.regular.differentiableAt (by decide)).hasFDerivAt.add sfReg.hasFDerivAt).add
      ((vjet.1.differentiable (by decide) z).hasFDerivAt.const_mul (ν*h^2))
    exact d.congr_of_eventuallyEq (Eventually.of_forall fun u=>congrFun eq u)
  have eq := congrArg (fun D : Plane→L[ℝ] ℝ=>D a) de.fderiv
  have ec : ‖fderiv ℝ E z‖≤C*h^3*ν := by rw [←norm_iteratedFDeriv_one]; exact err.bound 1 le_rfl
  have e : |fderiv ℝ E z a|≤C*h^3*ν := (ContinuousLinearMap.le_opNorm (fderiv ℝ E z) a).trans (by simpa only [na,mul_one] using ec)
  have vc : ‖fderiv ℝ V z‖≤M := by rw [←norm_iteratedFDeriv_one]; exact vjet.2 z 1 (by decide)
  have v : |fderiv ℝ V z a|≤M := (ContinuousLinearMap.le_opNorm (fderiv ℝ V z) a).trans (by simpa only [na,mul_one] using vc)
  change |fderiv ℝ S z a|≤_
  rw [eq]
  change |fderiv ℝ E z a+fderiv ℝ Sf z a+(ν*h^2)*fderiv ℝ V z a|≤_
  have t := abs_add_le (fderiv ℝ E z a+fderiv ℝ Sf z a) ((ν*h^2)*fderiv ℝ V z a)
  rw [abs_mul (ν*h^2),abs_of_nonneg (by positivity : 0≤ν*h^2)] at t
  have b := abs_add_le (fderiv ℝ E z a) (fderiv ℝ Sf z a)
  have hv := mul_le_mul_of_nonneg_left v (show 0≤ν*h^2 by positivity)
  have p := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 : h^3≤1) (show 0≤C*ν by positivity)
  have q := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 : h^2≤1) (show 0≤M*ν by positivity)
  change |fderiv ℝ Sf z a|≤K*ν at sfSlope
  exact t.trans (by nlinarith only [b,hv,p,q,e,sfSlope])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
