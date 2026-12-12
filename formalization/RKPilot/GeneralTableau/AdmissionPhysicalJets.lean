module
public import RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalColumn
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.Field

/-! Uniform high joint derivatives of the original physical RK output,
before division by radius squared. The two extra coordinates are
ν=ε and the signed actual step τ. Both closed zero faces use the
same box stage selector as at positive radius and step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

abbrev BaseInput := Plane × ℝ
abbrev StepInput := BaseInput × Plane

def jointInput (φ : ℝ → ℝ) (p : StepInput) : Plane :=
  chartInput φ p.2.1 p.1.2 p.1.1

def jointArgs (p : StepInput × Plane) : Plane × Plane :=
  (p.2,(p.1.2.1,p.1.2.1*p.1.1.1.2))

def jointRate {ρ : Radii} (J : Data ρ) (p : StepInput × Plane) : Plane :=
  vector J p.1.2.1 (p.1.2.1*p.1.1.1.2) p.2

def signedRate {ρ : Radii} (J : Data ρ) (p : StepInput × Plane) : Plane :=
  p.1.2.2 • jointRate J p

def jointStages {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : StepInput) : Fin n → Plane :=
  chartStages T J φ d p.2.1 p.2.2 p.1.2 p.1.1

def jointOutput {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : StepInput) : Plane :=
  chartOutput T J φ d p.2.1 p.2.2 p.1.2 p.1.1

/-- The undivided horizontal increment and undivided normal increment.
Neither contains a quotient at the zero-radius face. -/
def rawIncrement {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : StepInput) : Plane :=
  let out := jointOutput T J φ d p
  (out.1-p.1.1.1,out.2-φ out.1-p.2.1*p.1.2)

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
  {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}

theorem uniform_critical_rate_jets (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W) (m : ℕ) :
    ∃ P ≥ (1:ℝ), ∃ D ≥ (1:ℝ),
      (∀ J ∈ G, ∀ x, |x| < 3*U.δ → JetBound (𝕜 := ℝ) m P (φ J) x) ∧
      (∀ J ∈ G, ∀ p : Plane × Plane, ‖p‖ ≤ d/2 →
        JetBound (𝕜 := ℝ) m D (physicalRates J) p) := by
  obtain ⟨D,d1,field⟩ := uniform_rate_jets hΩ hn geo.field m
  have room (J) (hj : J∈G) (x) (hx : |x| < 3*U.δ) :
      ‖criticalPoint (φ J) x‖ ≤ d/2 := by
    change ‖(((x,φ J x),0):Plane × Plane)‖ ≤ d/2
    apply norm_prod_le_iff.mpr
    refine ⟨norm_prod_le_iff.mpr ⟨hx.le.trans geo.room.le,(geo.graph J hj x hx.le).1.trans ?_⟩,?_⟩
    · linarith only [geo.field.radius_pos]
    · simpa only [norm_zero] using (by linarith only [geo.field.radius_pos] : 0 ≤ d/2)
  have curve (J) (hj : J∈G) (x) (hx : |x| < 3*U.δ) :
      ContDiffAt ℝ ω (φ J) x ∧ ‖criticalPoint (φ J) x‖ ≤ 1 ∧
        (parts J 0 0 (x,φ J x)).1=0 :=
    ⟨(geo.graph J hj x hx.le).2.2.1,(room J hj x hx).trans (by linarith only [geo.field.radius_le_one]),
      (geo.graph J hj x hx.le).2.1⟩
  have vertical (J) (hj : J∈G) (x) (hx : |x| < 3*U.δ) :
      1/2 ≤ |rateColumn ((0,1),0) (fderiv ℝ (physicalRates J) (criticalPoint (φ J) x))| := by
    have f := field J hj _ (room J hj x hx)
    have cols := reference_columns (f.regular.differentiableAt (by simp))
    rw [← cols.2.2]
    have dp := geo.field.radius_pos
    have z : ‖((x,φ J x):Plane)‖ < d :=
      ((norm_fst_le (criticalPoint (φ J) x)).trans (room J hj x hx)).trans_lt (by linarith)
    have df := (f.regular.differentiableAt (by simp)).hasFDerivAt
    have axis : HasDerivAt (fun y : ℝ => (((x,y),0):Plane × Plane)) ((0,1),0) (φ J x) :=
      ((hasDerivAt_const (φ J x) x).prodMk (hasDerivAt_id' (φ J x))).prodMk
        (hasDerivAt_const (φ J x) (0:Plane))
    have line := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ J x)
      (df.comp_hasDerivAt_of_eq (φ J x) axis rfl)
    have ldiff : DifferentiableAt ℝ (fun y => (parts J 0 0 (x,y)).1) (φ J x) :=
      line.differentiableAt
    have e := fast_vertical (ε := 0) (lam := 0) geo.field geo.tolerance.1 hj z
      (by simpa using dp.le) (by simpa using dp.le) ldiff
    change |1+InnerReference.transverse J (φ J) x| ≤ η at e
    have l := (abs_le.mp e).2
    linarith only [l,geo.tolerance.2,neg_abs_le (InnerReference.transverse J (φ J) x)]
  obtain ⟨P,p1,crit⟩ := uniform_critical_jets curve vertical m (fun J hj x hx => field J hj _ (room J hj x hx))
  exact ⟨P,p1,D,d1,crit,field⟩

/-- The absolute-value slow-scale bound also on a small two-sided
parameter neighbourhood of the zero-radius face. -/
theorem signed_vector_lip (box : FieldBox Ω ρ G d K η) {J : Data ρ} (hj : J∈G)
    {ν L : ℝ} (v1 : |ν|≤1) (vd : |ν|≤d) (ld : |ν*L|≤d)
    {p q : Plane} (hp : ‖p‖≤d) (hq : ‖q‖≤d) :
    ‖vector J ν (ν*L) p-vector J ν (ν*L) q‖ ≤ K*‖p-q‖ := by
  have k0 := zero_le_one.trans box.bound_one
  have e := (box.lipschitz J hj p q ν ν (ν*L) (ν*L) (coords_le hp vd ld) (coords_le hq vd ld)).trans
    (mul_le_mul_of_nonneg_left (coords_fixed ..) k0)
  apply norm_prod_le_iff.mpr
  refine ⟨?_,?_⟩
  · exact (norm_fst_le (parts J ν (ν*L) p-parts J ν (ν*L) q)).trans e
  · change |ν*(parts J ν (ν*L) p).2-ν*(parts J ν (ν*L) q).2|≤_
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) v1).trans ((norm_snd_le _).trans e)

theorem joint_output_formula {n : ℕ} {T : Table n} {J : Data ρ} {ψ : ℝ → ℝ} {p : StepInput} :
    ∀ d, jointOutput T J ψ d p =
      jointInput ψ p + ∑ i, T.2.1 i • signedRate J (p,jointStages T J ψ d p i) := by
  intro d
  unfold jointOutput chartOutput stepOutput signedRate jointRate jointInput jointStages
  simp_rw [Finset.smul_sum,smul_smul,mul_comm p.2.2]

set_option maxHeartbeats 1400000 in
/-- Uniform actual physical increments of every finite joint order,
also differentiating in ν and in signed τ. The size and regularity
are proved on the whole buffer needed for the paper's collar cutoff. -/
theorem uniform_raw_increment_jets (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (δ8 : U.δ ≤ 1/8) (A1 : 1 ≤ A) (Hp : 0 < H) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ J ∈ G, ∀ θ : F.Param, ∀ w, ∀ r ∈ Ioc 0 R, r ≤ 1/2 →
      ∀ h ∈ Icc 0 (H/2), ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
      ∀ ν ∈ Icc 0 (r^2), ∀ τ ∈ Icc (-h) h,
        JetBound (𝕜 := ℝ) m C (rawIncrement (oriented (F.atParam θ) w) J (φ J) d) ((z,v),(ν,τ)) := by
  obtain ⟨P,p1,D,d1,curves,field⟩ := uniform_critical_rate_jets hΩ hn geo m
  have dp := geo.field.radius_pos
  have dmax := geo.field.radius_le_one
  have K0 := zero_le_one.trans geo.field.bound_one
  have B0 := zero_le_one.trans geo.budget
  let M := A+W+2
  have M1 : 1≤M := by dsimp [M]; linarith only [A1,geo.width]
  let inPoly := fun p : ℝ × StepInput =>
    (p.2.1.1.1,p.1+p.2.2.1*p.2.1.2)
  let Pj := (m.factorial : ℝ)*P*M^m
  obtain ⟨Q,_q1,qpoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := inPoly)
    (isCompact_closedBall 0 (max Pj M)) (fun _ _ => (show ContDiff ℝ ω inPoly by unfold inPoly; fun_prop).contDiffAt) m
  obtain ⟨V,v1,vpoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := jointArgs)
    (isCompact_closedBall 0 M) (fun _ _ => (show ContDiff ℝ ω jointArgs by unfold jointArgs; fun_prop).contDiffAt) m
  let qC := (m.factorial : ℝ)*Q*(max Pj M)^m
  let fC := (m.factorial : ℝ)*D*V^m
  let scale := fun p : Plane × StepInput => p.2.2.2 • ((p.1.1,p.2.2.1*p.1.2):Plane)
  obtain ⟨S,_s1,spoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := scale)
    (isCompact_closedBall 0 (max fC M)) (fun _ _ => (show ContDiff ℝ ω scale by unfold scale; fun_prop).contDiffAt) m
  let vC := (m.factorial : ℝ)*S*(max fC M)^m
  let C := max M (max qC vC)
  have C1 := M1.trans (le_max_left M (max qC vC))
  let O := C+B*((m.factorial : ℝ)*C*(implicitBudget ((B+1)*((m.factorial : ℝ)*C*C^m)) m)^m)
  have aone : 1≤(B+1)*((m.factorial : ℝ)*C*C^m) := by
    have a : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact one_le_mul_of_one_le_of_one_le (by linarith only [geo.budget])
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a C1) (one_le_pow₀ C1))
  have O1 : 1≤O := by
    have b := implicitBudget_one aone m
    dsimp [O]
    have oo : 0 ≤ B*((m.factorial : ℝ)*C*(implicitBudget ((B+1)*((m.factorial : ℝ)*C*C^m)) m)^m) :=
      mul_nonneg B0 (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans C1)) (pow_nonneg (zero_le_one.trans b) _))
    linarith only [C1,oo]
  let basePoly := fun p : StepInput => (p.1.1.1,p.2.1*p.1.2)
  obtain ⟨U₀,_u1,upoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := basePoly)
    (isCompact_closedBall 0 M) (fun _ _ => (show ContDiff ℝ ω basePoly by unfold basePoly; fun_prop).contDiffAt) m
  let heightC := (m.factorial : ℝ)*P*O^m
  refine ⟨max 1 (O+(U₀+heightC)),le_max_left ..,?_⟩
  intro J hj θ w r hr rhalf h hh z hz v hv ν hvν τ ht
  let T := oriented (F.atParam θ) w
  let p : StepInput := ((z,v),(ν,τ))
  let q := jointInput (φ J)
  let stage := jointStages T J (φ J) d
  let upd := signedRate J
  have δp := valid.1
  have vn : ν ≤ 1/4 := hvν.2.trans (by nlinarith only [mul_le_mul rhalf rhalf hr.1.le (by norm_num : (0:ℝ)≤1/2)])
  have νb : ν∈Icc 0 1 := ⟨hvν.1,by linarith only [vn]⟩
  have va : ν*(A+2)≤d/8 := (mul_le_mul_of_nonneg_right hvν.2 (by linarith)).trans (geo.radii r hr).2.1
  have vl : ν*W≤d/8 := (mul_le_mul_of_nonneg_right hvν.2 (by linarith [geo.width])).trans (geo.radii r hr).2.2
  have vd : ν≤d/8 := (le_mul_of_one_le_right hvν.1 geo.width).trans vl
  have ld : |ν*z.2|≤d/8 := by
    rw [abs_mul,abs_of_nonneg hvν.1]
    exact (mul_le_mul_of_nonneg_left (geo.detuning _ hz.2) hvν.1).trans vl
  have τh : |τ|≤h := abs_le.mpr ht
  have hH : h≤H := by linarith only [hh.2,Hp]
  have hcap : h*B*K≤U.δ/16 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH B0) K0).trans geo.steps
  have Hcap : B*(H*K)≤1/2 := by
    nlinarith only [geo.steps,δ8]
  have hsmall : h*B*K≤1/2 := by linarith only [hcap,δ8]
  have stay : h*B*K≤d/4 := by linarith only [hcap,geo.room,dp]
  have h1 : h≤1 := by
    have a := le_mul_of_one_le_right hh.1 geo.budget
    have b := le_mul_of_one_le_right (mul_nonneg hh.1 B0) geo.field.bound_one
    linarith only [a,b,hcap,δ8]
  have pn : ‖p‖≤M := by
    have zx := abs_le.mpr hz.1
    apply norm_prod_le_iff.mpr
    refine ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨zx.trans ?_,(geo.detuning _ hz.2).trans ?_⟩,hv.trans ?_⟩,
      norm_prod_le_iff.mpr ⟨by change |ν|≤M; rw [abs_of_nonneg hvν.1]; linarith only [vn,M1],
        τh.trans (h1.trans M1)⟩⟩
    all_goals dsimp [M]; linarith only [δ8,A1,geo.width]
  have xroom : |z.1| < 3*U.δ := by linarith only [abs_le.mpr hz.1,δp]
  have qn : ‖q p‖ ≤ 5*d/12 := by
    apply norm_prod_le_iff.mpr
    refine ⟨?_,?_⟩
    · change |z.1| ≤ _
      linarith only [abs_le.mpr hz.1,geo.room]
    · change |φ J z.1+ν*v|≤_
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg hvν.1]
      have b := mul_le_mul_of_nonneg_left (show |v|≤A+2 by linarith only [hv]) hvν.1
      linarith only [(geo.graph J hj _ xroom.le).1,va,b,dp]
  obtain ⟨row,wt⟩ := geo.tables θ w
  have slice := field_slice hΩ hn geo.field geo.tolerance.1 hj νb
    (vd.trans (by linarith)) (ld.trans (by linarith))
  obtain ⟨path⟩ := stage_path T (vector J ν (ν*z.2)) dp hh.1 geo.budget geo.field.bound_one row hsmall stay
    slice.bounded slice.lip (q p) (qn.trans (by linarith))
  have ident : stage p = path.stages τ := boxStages_path path τh
  have inside : ‖stage p‖ < d := ident ▸ path.inside τ τh
  have rows : Stages T.1 (vector J ν (ν*z.2)) τ (q p) (stage p) := ident ▸ path.rows τ τh
  have rate i := slice.bounded (stage p i) ((norm_le_pi_norm _ _).trans inside.le)
  have stageRoom (i : Fin (F.stages θ.1)) : ‖stage p i‖≤d/2 := by
    rw [rows i]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have e := weighted_sum _ _ (row i) K0 rate
    nlinarith only [qn,mul_le_mul τh e (norm_nonneg _) hh.1, hcap,geo.room,dp]
  have allStage : ‖stage p‖≤d/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr stageRoom
  have xout : |(jointOutput T J (φ J) d p).1| < 3*U.δ := by
    have travel := weighted_sum _ _ wt K0 rate
    have dx : |(jointOutput T J (φ J) d p).1-z.1| ≤ h*B*K := by
      change ‖(jointOutput T J (φ J) d p-q p).1‖ ≤ _
      apply (norm_fst_le _).trans
      unfold jointOutput chartOutput stepOutput
      change ‖q p+τ • ∑ i, T.2.1 i • vector J ν (ν*z.2) (stage p i)-q p‖≤_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul τh travel (norm_nonneg _) hh.1).trans_eq (by ring)
    have e := norm_le_norm_sub_add (jointOutput T J (φ J) d p).1 z.1
    simp only [Real.norm_eq_abs] at e
    linarith only [e,dx,hcap,abs_le.mpr hz.1,δp]
  let xpr : StepInput →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (ContinuousLinearMap.fst ℝ BaseInput Plane))
  have xp : ‖xpr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun v => by simp [xpr,Prod.norm_def])
  have qj : JetBound (𝕜 := ℝ) m qC q p := by
    have xj := (curves J hj _ xroom).comp (f := xpr)
      (JetBound.linear xpr (xp.trans M1) ((xpr.le_of_opNorm_le xp p).trans (by simpa using pn)) m) M1
    have pair : JetBound (𝕜 := ℝ) m (max Pj M) (fun p : StepInput => (φ J (xpr p),p)) p :=
      (xj.mono le_rfl (le_max_left ..)).prodMk
        (JetBound.linear (ContinuousLinearMap.id ℝ StepInput) (ContinuousLinearMap.norm_id_le.trans (M1.trans (le_max_right ..)))
          (pn.trans (le_max_right ..)) m)
    exact (qpoly _ (mem_closedBall_zero_iff.mpr pair.value)).comp
      (f := fun p : StepInput => (φ J (xpr p),p)) pair (M1.trans (le_max_right ..))
  have vjet (i : Fin (F.stages θ.1)) : JetBound (𝕜 := ℝ) m vC upd (p,stage p i) := by
    let t := (p,stage p i)
    have nz : ‖t‖≤M := norm_prod_le_iff.mpr ⟨pn,(stageRoom i).trans (by linarith only [dmax,M1])⟩
    have args := vpoly t (mem_closedBall_zero_iff.mpr nz)
    have qz : ‖jointArgs t‖≤d/2 := norm_prod_le_iff.mpr ⟨stageRoom i,norm_prod_le_iff.mpr
      ⟨by change |ν|≤_; rw [abs_of_nonneg hvν.1]; linarith only [vd,dp],
        ld.trans (by linarith only [dp])⟩⟩
    have fr := (field J hj _ qz).comp args v1
    let pr := ContinuousLinearMap.fst ℝ StepInput Plane
    have prn : ‖pr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simpa [pr] using norm_fst_le u)
    have prj : JetBound (𝕜 := ℝ) m M pr t := JetBound.linear pr (prn.trans M1) pn m
    have pair : JetBound (𝕜 := ℝ) m (max fC M) (fun p : StepInput × Plane => (physicalRates J (jointArgs p),p.1)) t :=
      (fr.mono le_rfl (le_max_left ..)).prodMk (prj.mono le_rfl (le_max_right ..))
    exact (spoly _ (mem_closedBall_zero_iff.mpr pair.value)).comp
      (f := fun p : StepInput × Plane => (physicalRates J (jointArgs p),p.1)) pair (M1.trans (le_max_right ..))
  have lip : ∀ᶠ a : StepInput in 𝓝 p, ∀ y u, ‖y‖≤d → ‖u‖≤d →
      ‖upd (a,y)-upd (a,u)‖ ≤ (H*K)*‖y-u‖ := by
    have a : ∀ᶠ a : StepInput in 𝓝 p, |a.2.1|<1 :=
      (show Continuous (fun a : StepInput => |a.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by change |ν|<1; rw [abs_of_nonneg hvν.1]; linarith only [vn])
    have b : ∀ᶠ a : StepInput in 𝓝 p, |a.2.1|<d :=
      (show Continuous (fun a : StepInput => |a.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by change |ν|<d; rw [abs_of_nonneg hvν.1]; linarith only [vd,dp])
    have c : ∀ᶠ a : StepInput in 𝓝 p, |a.2.1*a.1.1.2|<d :=
      (show Continuous (fun a : StepInput => |a.2.1*a.1.1.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (ld.trans_lt (by linarith only [dp]))
    have e : ∀ᶠ a : StepInput in 𝓝 p, |a.2.2|<H :=
      (show Continuous (fun a : StepInput => |a.2.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (τh.trans_lt (by linarith only [hh.2,Hp]))
    filter_upwards [a,b,c,e] with a ha hb hc he y u hy hu
    change ‖a.2.2 • jointRate J (a,y)-a.2.2 • jointRate J (a,u)‖≤_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    have lip := signed_vector_lip geo.field hj ha.le hb.le hc.le hy hu
    exact (mul_le_mul he.le lip (norm_nonneg _) Hp.le).trans_eq (by ring)
  have regV (i : Fin (F.stages θ.1)) : ContDiffAt ℝ ω (jointRate J) (p,stage p i) := by
    let t := (p,stage p i)
    let s := jointArgs t
    have sr : ContDiffAt ℝ ω (physicalRates J) s := (field J hj _
      (norm_prod_le_iff.mpr ⟨stageRoom i,norm_prod_le_iff.mpr
        ⟨by change |ν|≤_; rw [abs_of_nonneg hvν.1]; linarith only [vd,dp],
          ld.trans (by linarith only [dp])⟩⟩)).regular
    have rj := sr.comp t (show ContDiffAt ℝ ω jointArgs t by unfold jointArgs; fun_prop)
    unfold jointRate
    exact rj.fst.prodMk ((show ContDiffAt ℝ ω (fun a : StepInput × Plane => a.1.2.1) t by fun_prop).mul rj.snd)
  obtain ⟨sreg,srows⟩ := variable_step_germ (T := T) (V := jointRate J) (q := q)
    (τ := fun a : StepInput => a.2.2) inside rows qj.regular (by fun_prop) regV
    (mul_nonneg Hp.le K0) row Hcap lip
  have sreg' : ContDiffAt ℝ ω stage p := sreg
  have srows' : ∀ᶠ a in 𝓝 p, Stages T.1 (fun y => upd (a,y)) 1 (q a) (stage a) := by
    filter_upwards [srows] with a ha
    intro i
    have e := ha i
    change stage a i = q a+a.2.2 • ∑ j, T.1 i j • jointRate J (a,stage a j) at e
    change stage a i = q a+1 • ∑ j, T.1 i j • (a.2.2 • jointRate J (a,stage a j))
    simpa only [Finset.smul_sum,smul_smul,one_mul,mul_comm a.2.2] using e
  obtain ⟨_,output⟩ := implicit_stage_output_jets (T := T) (q := q) (U := upd) (S := stage) (p := p)
    m C1 geo.budget (mul_nonneg Hp.le K0) Hcap row wt
    (pn.trans (le_max_left ..)) (allStage.trans (by linarith only [dmax,C1])) inside
    (qj.mono le_rfl ((le_max_left ..).trans (le_max_right ..)))
    (fun i => (vjet i).mono le_rfl ((le_max_right ..).trans (le_max_right ..))) sreg' srows' lip.self_of_nhds
  have oj : JetBound (𝕜 := ℝ) m O (jointOutput T J (φ J) d) p := by
    exact output.congr (Eventually.of_forall fun a => joint_output_formula (p := a) d)
  let fstp := ContinuousLinearMap.fst ℝ ℝ ℝ
  have fpn : ‖fstp‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simpa [fstp] using norm_fst_le p)
  have phiJ : JetBound (𝕜 := ℝ) m heightC (fun p => φ J (jointOutput T J (φ J) d p).1) p :=
    (curves J hj _ xout).comp (f := fun p => (jointOutput T J (φ J) d p).1) (oj.map fstp fpn) O1
  let inj := ContinuousLinearMap.inr ℝ ℝ ℝ
  have injn : ‖inj‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simp [inj,Prod.norm_def])
  have baseJ := upoly _ (mem_closedBall_zero_iff.mpr pn)
  have normal := jet_sub oj (jet_add baseJ (phiJ.map inj injn))
  have eq : rawIncrement T J (φ J) d = fun a => jointOutput T J (φ J) d a -
      (basePoly a+inj (φ J (jointOutput T J (φ J) d a).1)) := by
    funext a; apply Prod.ext <;> simp [rawIncrement,basePoly,inj]; ring
  rw [eq]
  exact normal.mono le_rfl (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
