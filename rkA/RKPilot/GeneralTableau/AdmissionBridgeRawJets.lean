module
public import RKPilot.GeneralTableau.AdmissionDividedJets
public import RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.NormalColumn
import all RKPilot.GeneralTableau.Collar

/-! Higher derivatives of the actual bridge step with *independent* physical
height offset and detuning. These coordinates are used only to estimate the
same physical stage selector. In particular the derivative of order k in
the scaled bridge variables pays k physical direction factors before the
normal division. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets
open scoped ContDiff Topology BigOperators
noncomputable section

abbrev FreeInput := (Plane × Plane) × ℝ

def freePoint (φ : ℝ → ℝ) (p : FreeInput) : Plane :=
  (p.1.1.1,φ p.1.1.1+p.1.1.2)

def freeRate {ρ : Radii} (J : Data ρ) (p : FreeInput × Plane) : Plane :=
  vector J p.1.1.2.1 p.1.1.2.2 p.2

def freeStages {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : FreeInput) : Fin n → Plane :=
  boxStages T (vector J p.1.2.1 p.1.2.2) d p.2 (freePoint φ p)

def freeOutput {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : FreeInput) : Plane :=
  stepOutput T.2.1 (vector J p.1.2.1 p.1.2.2) p.2 (freePoint φ p) (freeStages T J φ d p)

/-- Undivided increment, in the coordinates (x, physical height offset).
The small parameter in the field and the physical detuning are separate
input variables, rather than being tied to the height offset. -/
def freeIncrement {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (d : ℝ) (p : FreeInput) : Plane :=
  let o := freeOutput T J φ d p
  (o.1-p.1.1.1,o.2-φ o.1-p.1.1.2)

theorem free_increment_zero_step {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (d : ℝ) (p : Plane × Plane) :
    freeIncrement T J φ d (p,0)=0 := by
  simp [freeIncrement,freeOutput,stepOutput,freePoint]

theorem free_output_formula {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (d : ℝ) (p : FreeInput) :
    freeOutput T J φ d p = freePoint φ p+
      ∑ i, T.2.1 i • (p.2 • freeRate J (p,freeStages T J φ d p i)) := by
  simp only [freeOutput,stepOutput,freeRate,Finset.smul_sum,smul_smul]
  simp_rw [mul_comm p.2]

/-- One zero face in time costs a factor |τ| in every base derivative.
The estimate differentiates the joint function, not a one-sided
quotient at a face. -/
theorem time_face_jet {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E × ℝ → Y} {x : E} {h C : ℝ} (h0 : 0≤h) (C0 : 0≤C) (k : ℕ)
    (reg : ∀ t∈Icc (-h) h, ContDiffAt ℝ ω f (x,t))
    (bd : ∀ t∈Icc (-h) h, ‖iteratedFDeriv ℝ (k+1) f (x,t)‖≤C)
    (zero : (fun q => f (q,0)) =ᶠ[𝓝 x] fun _ => 0)
    {τ : ℝ} (ht : τ∈Icc (-h) h) :
    ‖iteratedFDeriv ℝ k (fun q => f (q,τ)) x‖≤C*|τ| := by
  let I := Icc (-h) h
  let D := ({x}:Set E) ×ˢ I
  let g := iteratedFDeriv ℝ k f
  have z : (0:ℝ)∈I := ⟨by linarith,h0⟩
  have regD (p : E × ℝ) (hp : p∈D) : ContDiffAt ℝ ω f p := by
    rw [show p=(x,p.2) from Prod.ext hp.1 rfl]
    exact reg _ hp.2
  have bdD (p : E × ℝ) (hp : p∈D) : ‖iteratedFDeriv ℝ (k+1) f p‖≤C := by
    rw [show p=(x,p.2) from Prod.ext hp.1 rfl]
    exact bd _ hp.2
  have e := ((convex_singleton x).prod (convex_Icc (-h) h)).norm_image_sub_le_of_norm_fderiv_le
    (f := g) (fun p hp => (regD p hp).differentiableAt_iteratedFDeriv (by simp))
    (fun p hp => by rw [norm_fderiv_iteratedFDeriv]; exact bdD p hp)
    (show (x,0)∈D from ⟨rfl,z⟩) (show (x,τ)∈D from ⟨rfl,ht⟩)
  rw [show ‖((x,τ):E × ℝ)-(x,0)‖=|τ| by simp [Prod.norm_def,Real.norm_eq_abs]] at e
  have zeroJet := (zero.iteratedFDeriv ℝ k).eq_of_nhds
  rw [slice_jet (reg 0 z)] at zeroJet
  have zer : iteratedFDeriv ℝ k (fun _ : E => (0:Y)) x=0 := by
    by_cases hk : k=0
    · subst k; apply norm_eq_zero.mp; rw [norm_iteratedFDeriv_zero,norm_zero]
    · rw [iteratedFDeriv_const_of_ne hk,Pi.zero_apply]
  rw [zer] at zeroJet
  rw [slice_jet (reg τ ht)]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg C0 (abs_nonneg _))
  intro v
  have eq := congrArg (fun A : E [×k]→L[ℝ] Y => A v) zeroJet
  change g (x,0) (fun i => (v i,0))=0 at eq
  have est := (g (x,τ)-g (x,0)).le_of_opNorm_le e (fun i => (v i,0))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.inl_apply,
    sub_apply,eq,sub_zero,show ∀ a : E, ‖(a,(0:ℝ))‖=‖a‖ by intro a; simp [Prod.norm_def]] using est

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
  {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}

set_option maxHeartbeats 1800000 in
/-- Uniform joint derivatives also in the independent physical height
offset and physical detuning. The evaluation points are precisely the
buffered divided states, but no divided variable is differentiated
in this estimate. -/
theorem uniform_free_increment_jets (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (δ8 : U.δ≤1/8) (Hp : 0<H) (m : ℕ) :
    ∃ C≥(1:ℝ), ∀ J∈G, ∀ θ : F.Param, ∀ w, ∀ r∈Ioc 0 R, r≤1/2 →
      ∀ h∈Icc 0 (H/2), ∀ z∈chartRectangle U, ∀ v, |v|≤A+1 →
      ∀ τ∈Icc (-h) h,
        JetBound (𝕜 := ℝ) m C
          (freeIncrement (oriented (F.atParam θ) w) J (φ J) d)
          (((z.1,r^2*v),(r^2,r^2*z.2)),τ) := by
  obtain ⟨P,p1,D,d1,curves,field⟩ := uniform_critical_rate_jets hΩ hn geo m
  have dp := geo.field.radius_pos
  have dmax := geo.field.radius_le_one
  have K0 := zero_le_one.trans geo.field.bound_one
  have B0 := zero_le_one.trans geo.budget
  let M := 2+P
  have M1 : 1≤M := by dsimp [M]; linarith only [p1]
  let qPoly := fun a : ℝ × FreeInput => (a.2.1.1.1,a.1+a.2.1.1.2)
  let Pj := (m.factorial : ℝ)*P*M^m
  obtain ⟨Q,q1,qpoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := qPoly)
    (isCompact_closedBall 0 (max Pj M))
    (fun _ _ => (show ContDiff ℝ ω qPoly by unfold qPoly; fun_prop).contDiffAt) m
  let qC := (m.factorial : ℝ)*Q*(max Pj M)^m
  let args := fun a : FreeInput × Plane => (a.2,a.1.1.2)
  obtain ⟨V,v1,vpoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := args)
    (isCompact_closedBall 0 M)
    (fun _ _ => (show ContDiff ℝ ω args by unfold args; fun_prop).contDiffAt) m
  let fC := (m.factorial : ℝ)*D*V^m
  let scale := fun a : Plane × FreeInput => a.2.2 • ((a.1.1,a.2.1.2.1*a.1.2):Plane)
  obtain ⟨S,s1,spoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := scale)
    (isCompact_closedBall 0 (max fC M))
    (fun _ _ => (show ContDiff ℝ ω scale by unfold scale; fun_prop).contDiffAt) m
  let vC := (m.factorial : ℝ)*S*(max fC M)^m
  let C := max M (max qC vC)
  have C1 := M1.trans (le_max_left M (max qC vC))
  let O := C+B*((m.factorial : ℝ)*C*(implicitBudget ((B+1)*((m.factorial : ℝ)*C*C^m)) m)^m)
  have fac : 1≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have aone : 1≤(B+1)*((m.factorial : ℝ)*C*C^m) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [geo.budget])
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le fac C1) (one_le_pow₀ C1))
  have O1 : 1≤O := by
    have b := implicitBudget_one aone m
    dsimp only [O]
    exact C1.trans (le_add_of_nonneg_right (by positivity))
  let basePoly := fun a : FreeInput => a.1.1
  obtain ⟨U₀,u1,upoly⟩ := compact_jet_bound (𝕜 := ℝ) (f := basePoly)
    (isCompact_closedBall 0 M)
    (fun _ _ => (show ContDiff ℝ ω basePoly by unfold basePoly; fun_prop).contDiffAt) m
  let heightC := (m.factorial : ℝ)*P*O^m
  refine ⟨max 1 (O+(U₀+heightC)),le_max_left ..,?_⟩
  intro J hj θ w r hr rh h hh z hz v hv τ ht
  let T := oriented (F.atParam θ) w
  let ν := r^2
  let p : FreeInput := (((z.1,ν*v),(ν,ν*z.2)),τ)
  let q := freePoint (φ J)
  let stages := freeStages T J (φ J) d
  let upd := fun a : FreeInput × Plane => a.1.2 • freeRate J a
  have δp := valid.1
  have ν0 : 0≤ν := sq_nonneg r
  have ν1 : ν≤1/4 := by dsimp [ν]; nlinarith only [mul_le_mul rh rh hr.1.le (by norm_num : (0:ℝ)≤1/2)]
  have va : ν*(A+2)≤d/8 := (geo.radii r hr).2.1
  have vl : ν*W≤d/8 := (geo.radii r hr).2.2
  have vd : ν≤d/8 := (le_mul_of_one_le_right ν0 geo.width).trans vl
  have ld : |ν*z.2|≤d/8 := by rw [abs_mul,abs_of_nonneg ν0]; exact (mul_le_mul_of_nonneg_left (geo.detuning _ hz.2) ν0).trans vl
  have τh : |τ|≤h := abs_le.mpr ht
  have hcap : h*B*K≤U.δ/16 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show h≤H by linarith only [hh.2,Hp]) B0) K0).trans geo.steps
  have Hcap : B*(H*K)≤1/2 := by nlinarith only [geo.steps,δ8]
  have hsmall : h*B*K≤1/2 := by linarith only [hcap,δ8]
  have stay : h*B*K≤d/4 := by linarith only [hcap,geo.room,dp]
  have h1 : h≤1 := by
    have a := le_mul_of_one_le_right hh.1 geo.budget
    have b := le_mul_of_one_le_right (mul_nonneg hh.1 B0) geo.field.bound_one
    linarith only [a,b,hcap,δ8]
  have off : |ν*v|≤d/8 := by
    rw [abs_mul,abs_of_nonneg ν0]
    exact (mul_le_mul_of_nonneg_left (hv.trans (by linarith)) ν0).trans va
  have pn : ‖p‖≤M := by
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨?_,off.trans ?_⟩,norm_prod_le_iff.mpr ⟨?_,ld.trans ?_⟩⟩,
      τh.trans (h1.trans M1)⟩
    · change |z.1|≤M; linarith only [abs_le.mpr hz.1,δ8,M1]
    · linarith only [dmax,M1]
    · change |ν|≤M; rw [abs_of_nonneg ν0]; linarith only [ν1,M1]
    · linarith only [dmax,M1]
  have xroom : |z.1|<3*U.δ := by linarith only [abs_le.mpr hz.1,δp]
  have qn : ‖q p‖≤5*d/12 := by
    refine norm_prod_le_iff.mpr ⟨?_,?_⟩
    · change |z.1|≤_; linarith only [abs_le.mpr hz.1,geo.room]
    · change |φ J z.1+ν*v|≤_
      exact (abs_add_le ..).trans (by linarith only [(geo.graph J hj _ xroom.le).1,off,dp])
  obtain ⟨row,wt⟩ := geo.tables θ w
  have sl := field_slice hΩ hn geo.field geo.tolerance.1 hj (show ν∈Icc 0 1 from ⟨ν0,by linarith⟩)
    (vd.trans (by linarith)) (ld.trans (by linarith))
  obtain ⟨path⟩ := stage_path T (vector J ν (ν*z.2)) dp hh.1 geo.budget geo.field.bound_one row hsmall stay
    sl.bounded sl.lip (q p) (qn.trans (by linarith))
  have ident : stages p=path.stages τ := boxStages_path path τh
  have inside : ‖stages p‖<d := ident ▸ path.inside τ τh
  have rows : Stages T.1 (vector J ν (ν*z.2)) τ (q p) (stages p) := ident ▸ path.rows τ τh
  have stageRoom (i : Fin (F.stages θ.1)) : ‖stages p i‖≤d/2 := by
    rw [rows i]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have e := weighted_sum _ _ (row i) K0 (fun j => sl.bounded (stages p j) ((norm_le_pi_norm _ _).trans inside.le))
    nlinarith only [qn,mul_le_mul τh e (norm_nonneg _) hh.1,hcap,geo.room,dp]
  have allStage : ‖stages p‖≤d/2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr stageRoom
  have xout : |(freeOutput T J (φ J) d p).1|<3*U.δ := by
    have e := weighted_sum _ _ wt K0 (fun j => sl.bounded (stages p j) ((norm_le_pi_norm _ _).trans inside.le))
    have dx : |(freeOutput T J (φ J) d p).1-z.1|≤h*B*K := by
      change ‖(freeOutput T J (φ J) d p-q p).1‖≤_
      apply (norm_fst_le _).trans
      unfold freeOutput stepOutput
      change ‖q p+τ • ∑ i, T.2.1 i • vector J ν (ν*z.2) (stages p i)-q p‖≤_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul τh e (norm_nonneg _) hh.1).trans_eq (by ring)
    have e := norm_le_norm_sub_add (freeOutput T J (φ J) d p).1 z.1
    simp only [Real.norm_eq_abs] at e
    linarith only [e,dx,hcap,abs_le.mpr hz.1,δp]
  let xpr : FreeInput →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.fst ℝ (Plane × Plane) ℝ))
  have xp : ‖xpr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simp [xpr,Prod.norm_def])
  have qj : JetBound (𝕜 := ℝ) m qC q p := by
    have xj := (curves J hj _ xroom).comp (f := xpr)
      (JetBound.linear xpr (xp.trans M1) ((xpr.le_of_opNorm_le xp p).trans (by simpa using pn)) m) M1
    have pair : JetBound (𝕜 := ℝ) m (max Pj M) (fun a : FreeInput => (φ J (xpr a),a)) p :=
      (xj.mono le_rfl (le_max_left ..)).prodMk
        (JetBound.linear (ContinuousLinearMap.id ℝ FreeInput) (ContinuousLinearMap.norm_id_le.trans (M1.trans (le_max_right ..)))
          (pn.trans (le_max_right ..)) m)
    exact (qpoly _ (mem_closedBall_zero_iff.mpr pair.value)).comp
      (f := fun a : FreeInput => (φ J (xpr a),a)) pair (M1.trans (le_max_right ..))
  have vjet (i : Fin (F.stages θ.1)) : JetBound (𝕜 := ℝ) m vC upd (p,stages p i) := by
    let t := (p,stages p i)
    have nz : ‖t‖≤M := norm_prod_le_iff.mpr ⟨pn,(stageRoom i).trans (by linarith only [dmax,M1])⟩
    have aj := vpoly t (mem_closedBall_zero_iff.mpr nz)
    have ar : ‖args t‖≤d/2 := norm_prod_le_iff.mpr ⟨stageRoom i,norm_prod_le_iff.mpr
      ⟨by change |ν|≤_; rw [abs_of_nonneg ν0]; linarith only [vd,dp],ld.trans (by linarith only [dp])⟩⟩
    have fr := (field J hj _ ar).comp aj v1
    let pr := ContinuousLinearMap.fst ℝ FreeInput Plane
    have prn : ‖pr‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa [pr] using norm_fst_le a)
    have prj : JetBound (𝕜 := ℝ) m M pr t := JetBound.linear pr (prn.trans M1) pn m
    have pair : JetBound (𝕜 := ℝ) m (max fC M) (fun a : FreeInput × Plane => (physicalRates J (args a),a.1)) t :=
      (fr.mono le_rfl (le_max_left ..)).prodMk (prj.mono le_rfl (le_max_right ..))
    exact (spoly _ (mem_closedBall_zero_iff.mpr pair.value)).comp
      (f := fun a : FreeInput × Plane => (physicalRates J (args a),a.1)) pair (M1.trans (le_max_right ..))
  have lip : ∀ᶠ a : FreeInput in 𝓝 p, ∀ y u, ‖y‖≤d → ‖u‖≤d →
      ‖upd (a,y)-upd (a,u)‖≤(H*K)*‖y-u‖ := by
    have a : ∀ᶠ a : FreeInput in 𝓝 p, |a.1.2.1|<1 :=
      (show Continuous (fun a : FreeInput => |a.1.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by change |ν|<1; rw [abs_of_nonneg ν0]; linarith)
    have b : ∀ᶠ a : FreeInput in 𝓝 p, |a.1.2.1|<d :=
      (show Continuous (fun a : FreeInput => |a.1.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (by change |ν|<d; rw [abs_of_nonneg ν0]; linarith only [vd,dp])
    have c : ∀ᶠ a : FreeInput in 𝓝 p, |a.1.2.2|<d :=
      (show Continuous (fun a : FreeInput => |a.1.2.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (ld.trans_lt (by linarith only [dp]))
    have e : ∀ᶠ a : FreeInput in 𝓝 p, |a.2|<H :=
      (show Continuous (fun a : FreeInput => |a.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (τh.trans_lt (by linarith only [hh.2,Hp]))
    filter_upwards [a,b,c,e] with a ha hb hc he y u hy hu
    change ‖a.2 • freeRate J (a,y)-a.2 • freeRate J (a,u)‖≤_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    have rr := (geo.field.lipschitz J hj y u a.1.2.1 a.1.2.1 a.1.2.2 a.1.2.2
      (coords_le hy hb.le hc.le) (coords_le hu hb.le hc.le)).trans
      (mul_le_mul_of_nonneg_left (coords_fixed ..) K0)
    have ll : ‖freeRate J (a,y)-freeRate J (a,u)‖≤K*‖y-u‖ := by
      refine norm_prod_le_iff.mpr ⟨?_,?_⟩
      · change ‖(parts J a.1.2.1 a.1.2.2 y-parts J a.1.2.1 a.1.2.2 u).1‖≤_
        exact (norm_fst_le _).trans rr
      change |a.1.2.1*(parts J a.1.2.1 a.1.2.2 y).2-a.1.2.1*(parts J a.1.2.1 a.1.2.2 u).2|≤_
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans ((norm_snd_le _).trans rr)
    exact (mul_le_mul he.le ll (norm_nonneg _) Hp.le).trans_eq (by ring)
  have regV (i : Fin (F.stages θ.1)) : ContDiffAt ℝ ω (freeRate J) (p,stages p i) := by
    let t := (p,stages p i)
    have fieldRoom : ‖args t‖≤d/2 := norm_prod_le_iff.mpr ⟨stageRoom i,norm_prod_le_iff.mpr
      ⟨by change |ν|≤_; rw [abs_of_nonneg ν0]; linarith only [vd,dp],ld.trans (by linarith only [dp])⟩⟩
    have rr := (field J hj _ fieldRoom).regular.comp t
      (show ContDiffAt ℝ ω args t by unfold args; fun_prop)
    unfold freeRate
    exact rr.fst.prodMk ((show ContDiffAt ℝ ω (fun a : FreeInput × Plane => a.1.1.2.1) t by fun_prop).mul rr.snd)
  obtain ⟨sr,srows⟩ := variable_step_germ (T := T) (V := freeRate J) (q := q)
    (τ := fun a : FreeInput => a.2) inside rows qj.regular (by fun_prop) regV
    (mul_nonneg Hp.le K0) row Hcap lip
  have sreg : ContDiffAt ℝ ω stages p := sr
  have srows' : ∀ᶠ a in 𝓝 p, Stages T.1 (fun y => upd (a,y)) 1 (q a) (stages a) := by
    filter_upwards [srows] with a ha
    intro i
    have e := ha i
    change stages a i=q a+a.2 • ∑ j, T.1 i j • freeRate J (a,stages a j) at e
    change stages a i=q a+1 • ∑ j, T.1 i j • (a.2 • freeRate J (a,stages a j))
    simpa only [Finset.smul_sum,smul_smul,one_mul,mul_comm a.2] using e
  obtain ⟨_,output⟩ := implicit_stage_output_jets (T := T) (q := q) (U := upd) (S := stages) (p := p)
    m C1 geo.budget (mul_nonneg Hp.le K0) Hcap row wt
    (pn.trans (le_max_left ..)) (allStage.trans (by linarith only [dmax,C1])) inside
    (qj.mono le_rfl ((le_max_left ..).trans (le_max_right ..)))
    (fun i => (vjet i).mono le_rfl ((le_max_right ..).trans (le_max_right ..))) sreg srows' lip.self_of_nhds
  have oj : JetBound (𝕜 := ℝ) m O (freeOutput T J (φ J) d) p :=
    output.congr (Eventually.of_forall fun a => free_output_formula T J (φ J) d a)
  let fstp := ContinuousLinearMap.fst ℝ ℝ ℝ
  have fpn : ‖fstp‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simpa [fstp] using norm_fst_le a)
  have phiJ : JetBound (𝕜 := ℝ) m heightC (fun a => φ J (freeOutput T J (φ J) d a).1) p :=
    (curves J hj _ xout).comp (f := fun a => (freeOutput T J (φ J) d a).1) (oj.map fstp fpn) O1
  let inj := ContinuousLinearMap.inr ℝ ℝ ℝ
  have injn : ‖inj‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simp [inj,Prod.norm_def])
  have bj := upoly _ (mem_closedBall_zero_iff.mpr pn)
  have normj := jet_sub oj (jet_add bj (phiJ.map inj injn))
  have eq : freeIncrement T J (φ J) d = fun a => freeOutput T J (φ J) d a-
      (basePoly a+inj (φ J (freeOutput T J (φ J) d a).1)) := by
    funext a; apply Prod.ext <;> simp [freeIncrement,basePoly,inj]; ring
  rw [eq]
  exact normj.mono le_rfl (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
