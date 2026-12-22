module
public import RKPilot.GeneralTableau.AdmissionFlowJetLimit
public import RKPilot.GeneralTableau.IndependentWingBoundary

/-! Actual independent continuous collars, obtained as a zero-step
limit of the original high-jet numerical collars. This is a collar
existence theorem, not a full bridge admission. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical FlowLimit BridgeDetuning
open scoped ContDiff Topology
noncomputable section

structure NumericCollarData {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (U : Uniform) (φ : ℝ → ℝ) (w : Wing) (d r h B : ℝ)
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  joint : boundedJointJet 7 B S
  mixed : jetBounds (fun x L => (φ x+r^2*S (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi) 4 2
    (fun _ => B*r^2)
  room : ∀ z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi, ‖collarGraphPoint φ (r^2) S z‖≤3*d/8
  forward : ∀ z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    (e z).2=z.2 ∧ U.driftLo*h*r^2≤(e z).1-z.1 ∧ (e z).1-z.1≤U.driftHi*h*r^2 ∧
    ∀ q, branch T (vector J (r^2) (r^2*z.2)) U.stageRegion 1 h (collarGraphPoint φ (r^2) S z) q ↔
      q=collarGraphPoint φ (r^2) S (e z)
  inverse : ∀ z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    (e.symm z).2=z.2 ∧
    ∀ q, branch (inverseTable T) (vector J (r^2) (r^2*z.2)) U.stageRegion (-1) h (collarGraphPoint φ (r^2) S z) q ↔
      q=collarGraphPoint φ (r^2) S (e.symm z)

structure FlowCollarData {ρ : Radii} (J : Data ρ) (U : Uniform) (φ : ℝ → ℝ) (w : Wing)
    (d r B : ℝ) (S : Plane → ℝ) : Prop where
  joint : boundedJointJet 6 B S
  mixed : jetBounds (fun x L => (φ x+r^2*S (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi) 4 2
    (fun _ => B*r^2)
  room : ∀ z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    ‖collarGraphPoint φ (r^2) S z‖≤3*d/8 ∧ collarGraphPoint φ (r^2) S z∈U.graphRegion
  tangent : ∀ x∈collar U.δ w, ∀ L∈Icc U.Llo U.Lhi,
    let f := parts J (r^2) (r^2*L) (collarGraphPoint φ (r^2) S (x,L))
    r^2*f.2=derivWithin (fun x => φ x+r^2*S (x,L)) (collar U.δ w) x*f.1 ∧
      U.driftLo*r^2≤f.1 ∧ f.1≤U.driftHi*r^2

theorem collar_uniqueDiff {U : Uniform} (valid : U.valid) (w : Wing) :
    UniqueDiffOn ℝ (collar U.δ w) := by
  cases w <;> simp only [collar] <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]

theorem collar_coordinate_bound {U : Uniform} (valid : U.valid) (w : Wing) {x : ℝ}
    (hx : x∈collar U.δ w) : |x|≤2*U.δ := by
  cases w <;> simp only [collar,mem_Icc] at hx <;> apply abs_le.mpr <;>
    constructor <;> linarith only [valid.1,hx.1,hx.2]

theorem error_tendsto {ι : Type*} {l : Filter ι} {a b h : ι → ℝ} {B g : ℝ}
    (hl : Tendsto h l (𝓝 0)) (bl : Tendsto b l (𝓝 g))
    (err : ∀ᶠ i in l, |a i-b i|≤B*h i) : Tendsto a l (𝓝 g) := by
  have z : Tendsto (fun i => a i-b i) l (𝓝 0) :=
    squeeze_zero_norm' err (by simpa using hl.const_mul B)
  have t : Tendsto (fun i => a i-b i+b i) l (𝓝 g) := by simpa only [zero_add] using z.add bl
  exact t.congr' (Eventually.of_forall fun i => by ring)

set_option maxHeartbeats 1700000 in
/-- Pass the genuine continued RK law to the flow collar, keeping
the full C_x^4 C_L^2 norm. The drift is inherited, so the division in
the spatial tangency equation is by a nonzero physical speed. -/
theorem flow_collar_of_steps {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {w : Wing} {d r Bₛ Bt K : ℝ}
    {h : ℕ → ℝ} {S : ℕ → Plane → ℝ} {e : ℕ → Plane ≃ₜ Plane}
    (u : Ultrafilter ℕ) (valid : U.valid) (region : U.stageRegion=ball 0 d)
    (graphRegion : U.graphRegion=ball 0 (d/2)) (dp : 0<d) (rp : 0<r)
    (B0 : 0≤Bₛ) (K0 : 0≤K)
    (row : A06.RowBound T.1 Bt) (wt : ∑ j, |T.2.1 j|≤Bt) (ord : orderTwo T)
    (curve : ∀ x, |x|≤3*U.δ → ContDiffAt ℝ ω φ x)
    (bound : ∀ L∈Icc U.Llo U.Lhi, ∀ p, ‖p‖≤d → ‖vector J (r^2) (r^2*L) p‖≤K)
    (lip : ∀ L∈Icc U.Llo U.Lhi, ∀ p q, ‖p‖≤d → ‖q‖≤d →
      ‖vector J (r^2) (r^2*L) p-vector J (r^2) (r^2*L) q‖≤K*‖p-q‖)
    (hl : Tendsto h (u : Filter ℕ) (𝓝 0)) (hp : ∀ i, 0<h i)
    (g : ∀ i, NumericCollarData J T U φ w d r (h i) Bₛ (S i) (e i)) :
    ∃ Sf : Plane → ℝ, FlowCollarData J U φ w d r Bₛ Sf := by
  obtain ⟨Sf,sreg,sbd,sl,dl⟩ := global_joint_limit u 6 B0 (fun i => (g i).joint.1) (fun i => (g i).joint.2)
  have sj : boundedJointJet 6 Bₛ Sf := ⟨sreg,sbd⟩
  let ν := r^2
  have vp : 0<ν := sq_pos_of_pos rp
  let P := collarGraphPoint φ ν Sf
  let Pi := fun i => collarGraphPoint φ ν (S i)
  let E := 2*Bt^2*K^2
  have W0 : 0≤E := by dsimp [E]; positivity
  have pl (z : Plane) : Tendsto (fun i => Pi i z) (u : Filter ℕ) (𝓝 (P z)) :=
    tendsto_const_nhds.prodMk_nhds (((sl z).const_mul ν).const_add (φ z.1))
  have room (z : Plane) (hz : z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi) : ‖P z‖≤3*d/8 :=
    le_of_tendsto (pl z).norm (Eventually.of_forall fun i => (g i).room z hz)
  have mixed : jetBounds (fun x L => (φ x+r^2*Sf (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi) 4 2
      (fun _ => Bₛ*r^2) := by
    apply literal_mixed_bounds (n := 6) (f := fun p => r^2*Sf p) (by decide)
    · exact collar_uniqueDiff valid w
    · exact uniqueDiffOn_Icc valid.2.1
    · intro p _
      change φ p.1+r^2*Sf p-φ p.1=r^2*Sf p
      ring
    · exact scaled_joint_jet sj
  refine ⟨Sf,sj,mixed,fun z hz => ⟨room z hz,?_⟩,?_⟩
  · rw [graphRegion,mem_ball_zero_iff]
    exact (room z hz).trans_lt (by linarith only [dp])
  intro x hx L hL
  let z : Plane := (x,L)
  have hz : z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hL⟩
  let V := vector J ν (ν*L)
  let O := fun i => Pi i (e i z)
  let a := fun i => (e i z).1-x
  let b := fun i => (O i).2-(Pi i z).2
  let v := V (P z)
  have mesh (i : ℕ) := (g i).forward z hz
  have alo (i : ℕ) : U.driftLo*h i*ν≤a i := (mesh i).2.1
  have ahi (i : ℕ) : a i≤U.driftHi*h i*ν := (mesh i).2.2.1
  have apos (i : ℕ) : 0<a i := (mul_pos (mul_pos valid.2.2.2.1 (hp i)) vp).trans_le (alo i)
  have baseeq (i : ℕ) : e i z-z=a i • ((1,0):Plane) := by
    apply Prod.ext
    · simp [a,z]
    · simp [mesh i,z]
  have vcont : ContinuousOn V (closedBall (0:Plane) d) := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨K,K0⟩) _).continuousOn
    intro p hp q hq
    rw [dist_eq_norm,dist_eq_norm]
    exact lip L hL p q (by simpa using hp) (by simpa using hq)
  have pimem (i : ℕ) : Pi i z∈closedBall (0:Plane) d :=
    mem_closedBall_zero_iff.mpr ((g i).room z hz |>.trans (by linarith only [dp]))
  have pmem : P z∈closedBall (0:Plane) d :=
    mem_closedBall_zero_iff.mpr ((room z hz).trans (by linarith only [dp]))
  have vl : Tendsto (fun i => V (Pi i z)) (u : Filter ℕ) (𝓝 v) :=
    (vcont (P z) pmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨pl z,Eventually.of_forall pimem⟩)
  have small : ∀ᶠ i in (u : Filter ℕ), h i*Bt*K<1/2 := by
    have t : Tendsto (fun i => h i*Bt*K) (u : Filter ℕ) (𝓝 0) := by simpa using (hl.mul_const Bt).mul_const K
    exact t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have err : ∀ᶠ i in (u : Filter ℕ), |a i-h i*(V (Pi i z)).1|≤E*(h i)^2 ∧
      |b i-h i*(V (Pi i z)).2|≤E*(h i)^2 := by
    filter_upwards [small] with i hs
    have br : branch T V U.stageRegion 1 (h i) (Pi i z) (O i) := ((mesh i).2.2.2 _).mpr rfl
    have er := continued_endpoint_error (region ▸ br) (hp i).le row wt ord.2.1 K0
      (by simpa [abs_of_pos (hp i)] using hs.le) (lip L hL)
    have normerr : ‖O i-Pi i z-h i • V (Pi i z)‖≤E*(h i)^2 := by
      have b := mul_le_mul_of_nonneg_left (bound L hL _ (mem_closedBall_zero_iff.mp (pimem i)))
        (show 0≤2*Bt^2*K*(h i)^2 by positivity)
      refine (by simpa only [one_mul] using er : ‖O i-Pi i z-h i • V (Pi i z)‖≤
        2*Bt^2*K*(h i)^2*‖V (Pi i z)‖).trans (b.trans_eq (by dsimp [E]; ring))
    exact ⟨(norm_fst_le _).trans normerr,(norm_snd_le _).trans normerr⟩
  have errdiv {t s H : ℝ} (pos : 0<H) (e : |t-H*s|≤E*H^2) :
      |t/H-s|≤E*H := by
    rw [show t/H-s=(t-H*s)/H by field_simp,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact e.trans_eq (by ring)
  have al := error_tendsto (a := fun i => a i/h i) hl (continuous_fst.continuousAt.tendsto.comp vl)
    (err.mono fun i hi => errdiv (hp i) hi.1)
  have bl := error_tendsto (a := fun i => b i/h i) hl (continuous_snd.continuousAt.tendsto.comp vl)
    (err.mono fun i hi => errdiv (hp i) hi.2)
  have speed : v.1∈Icc (U.driftLo*ν) (U.driftHi*ν) := isClosed_Icc.mem_of_tendsto al
    (Eventually.of_forall fun i => ⟨(le_div_iff₀ (hp i)).mpr (by nlinarith only [alo i]),
      (div_le_iff₀ (hp i)).mpr (by nlinarith only [ahi i])⟩)
  have vp1 : 0<v.1 := (mul_pos valid.2.2.2.1 vp).trans_le speed.1
  have alim : Tendsto a (u : Filter ℕ) (𝓝 0) := by
    have t := al.mul hl
    simp only [mul_zero] at t
    exact t.congr' (Eventually.of_forall fun i => by field_simp [(hp i).ne'])
  have target : Tendsto (fun i => (e i z).1) (u : Filter ℕ) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => mem_compl_singleton_iff.mpr (by
      have p := apos i; dsimp [a] at p; exact ne_of_gt (sub_pos.mp p))⟩
    have t : Tendsto (fun i => a i+x) (u : Filter ℕ) (𝓝 x) := by simpa only [zero_add] using alim.add_const x
    exact t.congr' (Eventually.of_forall fun i => by dsimp [a]; ring)
  have phireg := (curve x ((collar_coordinate_bound valid w hx).trans (by linarith only [valid.1]))).differentiableAt (by simp)
  have phiSlope := phireg.hasDerivAt.tendsto_slope.comp target
  simp only [Function.comp_def,slope_def_field] at phiSlope
  have Squot (i : ℕ) :
      |(S i (e i z)-S i z)/a i-fderiv ℝ (S i) z (1,0)|≤Bₛ*a i := by
    have reg := (g i).joint.1.of_le (show (2:ℕ∞ω)≤7 by decide)
    have rem := NumericRoot.vector_quadratic_remainder (s := univ) (convex_univ : Convex ℝ (univ : Set Plane))
      B0 (fun p _ => (reg.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
      (fun p _ q _ => global_derivative_lip reg (fun p => (g i).joint.2 p 2 (by decide)) p q)
      (mem_univ z) (mem_univ (e i z))
    rw [baseeq i,map_smul,smul_eq_mul] at rem
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (apos i),
      show ‖((1,0):Plane)‖=1 by norm_num [Prod.norm_def],mul_one] at rem
    rw [show (S i (e i z)-S i z)/a i-fderiv ℝ (S i) z (1,0) =
      (S i (e i z)-S i z-a i*fderiv ℝ (S i) z (1,0))/a i by field_simp [(apos i).ne'],
      abs_div,abs_of_pos (apos i),div_le_iff₀ (apos i)]
    exact rem.trans_eq (by ring)
  have Sder := ((ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.tendsto _).comp (dl (by decide) z)
  have SlopeS := error_tendsto alim Sder (Eventually.of_forall Squot)
  have q1 : Tendsto (fun i => b i/a i) (u : Filter ℕ) (𝓝 (v.2/v.1)) := by
    apply (bl.div al vp1.ne').congr'
    apply Eventually.of_forall
    intro i
    change (b i/h i)/(a i/h i)=b i/a i
    field_simp [(hp i).ne',(apos i).ne']
  have q2 : Tendsto (fun i => b i/a i) (u : Filter ℕ)
      (𝓝 (deriv φ x+ν*fderiv ℝ Sf z (1,0))) := by
    apply (phiSlope.add (SlopeS.const_mul ν)).congr'
    apply Eventually.of_forall
    intro i
    change (φ (e i z).1-φ x)/a i+ν*((S i (e i z)-S i z)/a i)=b i/a i
    unfold b O Pi collarGraphPoint
    change _=(φ (e i z).1+ν*S i (e i z)-(φ x+ν*S i z))/a i
    ring
  have exactSlope := tendsto_nhds_unique q2 q1
  have md : HasDerivAt (fun x => φ x+ν*Sf (x,L))
      (deriv φ x+ν*fderiv ℝ Sf z (1,0)) x :=
    phireg.hasDerivAt.add (((sreg.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L))).const_mul ν)
  have reader := md.hasDerivWithinAt.derivWithin (collar_uniqueDiff valid w x hx)
  change v.2=derivWithin (fun x => φ x+ν*Sf (x,L)) (collar U.δ w) x*v.1 ∧ _ ∧ _
  rw [reader]
  exact ⟨((eq_div_iff vp1.ne').mp exactSlope).symm,speed.1,speed.2⟩


set_option maxHeartbeats 1000000 in
/-- Nonempty actual collars for both dynamics and both wings, with
one full mixed bound on a common independent rectangle. All
numerical labels and steps may be chosen independently of the flow
collar. The conclusion stops at the collar, not the section. -/
theorem uniform_actual_collar_pair {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ B>0, ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0,
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R,
        (∃ Sf : Wing→Plane→ℝ, ∀ w, FlowCollarData J U (φ J) w d r B (Sf w)) ∧
        ∀ θ : F.Param, ∀ h∈Ioc 0 H,
          ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane),
            ∀ w, NumericCollarData J (F.atParam θ) U (φ J) w d r h B (S w) (e w) := by
  classical
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  let Ω' : Radii := fun i => min (Ω i) (a/4)
  have small (i : Fin 4) : 0<Ω' i ∧ Ω' i<ρ i :=
    ⟨lt_min (hΩ i).1 (by have := box.radius_pos; positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,kp,C,cp,ℓ,lp,M,mp,B,Bp,B₂,bp,A,ap,U,φ,d,dp,χ,Kχ,kχ,
    valid,region,graphRegion,lo,hi,crit,curve,cut,win,domain,selected⟩ :=
    uniform_actual_numerical_collar_high_jets small hn F CW 0 0
  let R' := min R 1
  have R'p : 0<R' := lt_min Rp zero_lt_one
  have rad {r : ℝ} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  let i₀ : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i₀,Classical.choice (F.nonempty i₀)⟩
  obtain ⟨Bt,bt₁,tables⟩ := A06.family_bounds F
  obtain ⟨rows,_,weights⟩ := tables θ₀
  have probe : ((d/2,0):Plane)∈U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have da : d≤a := by
    have e := ((domain R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe) 0).trans_le
      (min_le_right (Ω 0) (a/4))
    have f : d/2<a/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using e
    linarith only [f,box.radius_pos]
  refine ⟨R',R'p,H,Hp,B₂,bp,U,φ,d,dp,valid,region,graphRegion,lo,hi,crit,
    (fun r hr L hL p hp i => (domain r (rad hr) L hL p hp i).trans_le (min_le_left ..)),
    (fun J hj r hr => win J hj r (rad hr)),?_⟩
  intro J hj r hr
  have vp : r^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,by
    have r1 := hr.2.trans (min_le_right .. : R'≤1)
    nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]⟩
  have fields (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : r^2≤a ∧ |r^2*L|≤a := by
    have co := domain r (rad hr) L hl _ probe
    have e : r^2<a/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using
      ((co 2).trans_le (min_le_right (Ω 2) (a/4)))
    have f : |r^2*L|<a/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs] using
      ((co 3).trans_le (min_le_right (Ω 3) (a/4)))
    exact ⟨by linarith only [e,box.radius_pos],by linarith only [f,box.radius_pos]⟩
  have rate (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :=
    field_slice hΩ hn box (by norm_num) hj vp (fields L hl).1 (fields L hl).2
  have numeric (θ : F.Param) (h : ℝ) (hh : h∈Ioc 0 H) (w : Wing) :
      ∃ S e, NumericCollarData J (F.atParam θ) U (φ J) w d r h B₂ S e := by
    obtain ⟨Q,_,_,_,_,sel⟩ := selected J hj w
    obtain ⟨E,P,D,S,e,g,joint,mixed,room⟩ := sel θ r (rad hr) h hh
    refine ⟨S,forwardCollarBase w e,joint,mixed,room,?_,?_⟩
    · intro z hz
      have law := g.location.physical_branches hz
      exact ⟨law.2.2.1,(g.drift z hz).1,(g.drift z hz).2,law.2.2.2.2.1⟩
    · intro z hz
      have law := g.location.physical_branches hz
      exact ⟨law.2.2.2.1,law.2.2.2.2.2⟩
  have approximation (i : ℕ) (w : Wing) := numeric θ₀ (positiveSteps H i) (positiveSteps_mem Hp i) w
  choose S e data using approximation
  obtain ⟨u,ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim := (positiveSteps_limit H).mono_left ul
  have flow (w : Wing) :=
    flow_collar_of_steps (T := F.atParam θ₀) (J := J) (φ := φ J) (w := w)
      (h := positiveSteps H) u valid region graphRegion dp hr.1 bp.le (zero_le_one.trans box.bound_one)
      rows weights (F.order θ₀.1 θ₀.2) (curve J hj)
      (fun L hl p hp => (rate L hl).bounded p (hp.trans da))
      (fun L hl p q hp hq => (rate L hl).lip p q (hp.trans da) (hq.trans da))
      hlim (fun i => (positiveSteps_mem Hp i).1) (fun i => data i w)
  choose Sf exactFlow using flow
  refine ⟨⟨Sf,exactFlow⟩,?_⟩
  intro θ h hh
  choose N eN cert using numeric θ h hh
  exact ⟨N,eN,cert⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
