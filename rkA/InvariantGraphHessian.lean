module
public import InvariantGraphC2
public import RKPilot.GeneralTableau.StripHessian
import all RKPilot.GeneralTableau.GraphTransform
import all RKPilot.GeneralTableau.CoupledInverse

/-! The uniform Hessian of the selected general RK graph, obtained from its
exact second-jet equation on the completed base. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

theorem stripSecond.forcing {T : Plane × ℝ → Plane} {V : Plane × ℝ → ℝ} {A ν h Q ℓ : ℝ}
    (jets : stripSecond T V A ν h Q) {z : Plane} {v : ℝ} (strip : |v| ≤ A)
    (vp : ν ≤ 1) (hp : 0 ≤ h) (qp : 0 ≤ Q)
    {s t : Plane →L[ℝ] ℝ} (src : ‖s‖ ≤ ℓ) (dst : ‖t‖ ≤ ℓ) (a b : Plane) :
    |secondJetForcing T V (z,v) s t a b| ≤ Q*(1+ℓ)^3*h*‖a‖*‖b‖ := by
  have lp := (norm_nonneg _).trans src
  have lift (u : Plane) : ‖graphPlane s u‖ ≤ (1+ℓ)*‖u‖ := norm_prod_le_iff.mpr
    ⟨by change ‖u‖ ≤ _; linarith only [mul_nonneg lp (norm_nonneg u)],
     (s.le_of_opNorm_le src _).trans (by linarith only [norm_nonneg u])⟩
  obtain ⟨bx,bn⟩ := jets z v strip
  have bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane × ℝ → Y}
      (cap : ‖iteratedFDeriv ℝ 2 f (z,v)‖ ≤ Q*h) :
      ‖secondVariation f (z,v) (graphPlane s a) (graphPlane s b)‖ ≤
        Q*h*((1+ℓ)*‖a‖)*((1+ℓ)*‖b‖) :=
    (SecondVariation.norm_bound cap _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (lift a) (mul_nonneg qp hp)) (lift b) (norm_nonneg _) (by positivity))
  have prop := (t.le_of_opNorm_le dst _).trans (mul_le_mul_of_nonneg_left
    (bound (bx.trans (mul_le_of_le_one_right (mul_nonneg qp hp) vp))) lp)
  unfold secondJetForcing
  exact (abs_sub ..).trans ((add_le_add (bound bn) prop).trans_eq (by ring))

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}
variable {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
variable {d ν h A κ C ℓ K Q : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
variable {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- Absorb the actual Hessian at its predecessor. The factor h in the forcing
cancels the order-two gap even when h is arbitrarily small at fixed radius. -/
theorem coupledChart.uniform_graph_curvature (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (jets : stripSecond (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (fixed : invariantStripGraph E P A S)
    (reg : ContDiff ℝ 2 S) (slope : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ)
    (law : invariantSecondJet (fun s => E s.2 s.1) (fun s => P s.1 s.2) S e)
    (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C) (qp : 0 ≤ Q) (νb : ν ∈ Icc 0 1) :
    ∀ y, ‖iteratedFDeriv ℝ 2 S y‖ ≤ 8*Q*(1+ℓ)^3/κ := by
  let T₀ := fun s : Plane × ℝ => E s.2 s.1
  let V := fun s : Plane × ℝ => P s.1 s.2
  let k := C*h*ν
  let m := 1-κ*h
  let β := 1-k*(1+ℓ)
  let N := m+ℓ*k
  let F := Q*(1+ℓ)^3
  have lp := (norm_nonneg _).trans (slope 0)
  have kp : 0 ≤ k := mul_nonneg (mul_nonneg cp hp.le) νb.1
  have m0 : 0 ≤ m := by dsimp [m]; linarith only [rates.gap_cap]
  have βhalf : 1/2 ≤ β := by dsimp [β,k]; linarith only [rates.small]
  have βp : 0 < β := by linarith only [βhalf]
  have ip : 0 ≤ β⁻¹ := inv_nonneg.mpr βp.le
  have Np : 0 ≤ N := add_nonneg m0 (mul_nonneg lp kp)
  have fp : 0 ≤ F := by dsimp [F]; positivity
  have gap : N/β^2 ≤ 1-κ*h/2 := rates.powers 2 (by decide)
  let B := Set.range (fun z => ‖iteratedFDeriv ℝ 2 S z‖)
  let M := sSup B
  obtain ⟨M₀,_,b₀⟩ := c.graph_curvature_bounded cut fixed reg (mul_pos κp hp)
  have bounded : BddAbove B := ⟨M₀,fun _ ⟨z,hz⟩ => hz ▸ b₀ z⟩
  have cap (z) : ‖iteratedFDeriv ℝ 2 S z‖ ≤ M := le_csSup bounded (Set.mem_range_self z)
  have mp := (norm_nonneg _).trans (cap 0)
  have eq : (D : _ → _) = fun s => (T₀ s,V s) := funext fun s => c.forward s.1 s.2
  have ambient := c.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  obtain ⟨er,br,_⟩ := c.graph_regularity step.inverse (mul_nonneg kp (by linarith)) rates.small
    (show (2:ℕ∞ω) ≠ 0 by decide) (by simp) reg
  have source (z a b : Plane) :
      |secondVariation S (e z) (fderiv ℝ (e : Plane → Plane) z a) (fderiv ℝ (e : Plane → Plane) z b)| ≤
        (N*M+F*h)*‖a‖*‖b‖ := by
    let s := (z,S z)
    let q := secondVariation S z a b
    have vertical {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane × ℝ → Y} {k' : ℝ}
        (regf : ContDiff ℝ 2 f) (pos : 0 ≤ k') (height : ∀ u v, ‖f (z,u)-f (z,v)‖ ≤ k'*|u-v|) :
        ‖fderiv ℝ f s (0,q)‖ ≤ k'*|q| := by
      let L := ContinuousLinearMap.inr ℝ Plane ℝ
      have vcol := (regf.differentiable (by decide) s).hasFDerivAt.comp (S z)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (S z))
      have bd := norm_fderiv_le_of_lip' ℝ (f := fun t => f (z,t)) pos (x₀ := S z)
        (Eventually.of_forall fun t => height t (S z))
      rw [show fderiv ℝ (fun t => f (z,t)) (S z) = _ from vcol.fderiv] at bd
      exact ((fderiv ℝ f s).comp L).le_of_opNorm_le bd q
    have bV := vertical ambient.snd m0 (c.graphBlocks.normalHeight z)
    have bT := vertical ambient.fst kp (c.graphBlocks.height z)
    have proj := ((fderiv ℝ S (e z)).le_of_opNorm_le (slope _) _).trans (mul_le_mul_of_nonneg_left bT lp)
    have coef := (abs_sub (fderiv ℝ V s (0,q)) (fderiv ℝ S (e z) (fderiv ℝ T₀ s (0,q)))).trans
      (add_le_add bV proj)
    have qc : |q| ≤ M*‖a‖*‖b‖ := SecondVariation.norm_bound (cap z) _ _
    have ch : |fderiv ℝ V s (0,q)-fderiv ℝ S (e z) (fderiv ℝ T₀ s (0,q))| ≤ N*(M*‖a‖*‖b‖) :=
      (coef.trans_eq (show m*|q|+ℓ*(k*|q|) = N*|q| by dsimp [N]; ring)).trans
        (mul_le_mul_of_nonneg_left qc Np)
    rw [law z a b]
    exact (abs_add_le ..).trans ((add_le_add ch (jets.forcing (fixed.1 z) νb.2 hp.le qp
      (slope z) (slope (e z)) a b)).trans_eq (by dsimp [F]; ring))
  have pre (y : Plane) : ‖fderiv ℝ (e.symm : Plane → Plane) y‖ ≤ β⁻¹ :=
    norm_fderiv_le_of_lip' ℝ ip (Eventually.of_forall fun t => by
      rw [← div_eq_inv_mul]; apply (le_div_iff₀ βp).mpr
      rw [mul_comm _ β]; exact step.inverse.lower t y)
  have supineq : M ≤ (N*M+F*h)*(β⁻¹)^2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    apply SecondVariation.norm_of_unit (by positivity)
    intro a b ha hb
    let u := fderiv ℝ (e.symm : Plane → Plane) y
    have un (t : Plane) (ht : ‖t‖ ≤ 1) : ‖u t‖ ≤ β⁻¹ :=
      (u.le_of_opNorm_le (pre y) t).trans (mul_le_of_le_one_right ip ht)
    let z := e.symm y
    have ident : (fun t : Plane => e (e.symm t)) = id := funext e.apply_symm_apply
    have di := (er.differentiable (by decide) z).hasFDerivAt.comp y (br.differentiable (by decide) y).hasFDerivAt
    have inv (t : Plane) : fderiv ℝ (e : Plane → Plane) z (u t) = t :=
      congrArg (fun L : Plane →L[ℝ] Plane => L t) (di.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun ident))))
    have ine := source z (u a) (u b)
    rw [inv,inv,show e z = y from e.apply_symm_apply _] at ine
    exact ine.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (un a ha) (by positivity))
      (un b hb) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have inv2 : (β⁻¹)^2 ≤ 4 := by
    have bi : β⁻¹ ≤ 2 := by rw [inv_le_comm₀ βp (by norm_num : (0:ℝ) < 2)]; simpa using βhalf
    nlinarith only [mul_le_mul bi bi ip (by norm_num : (0:ℝ) ≤ 2)]
  have split : (N*M+F*h)*(β⁻¹)^2 = (N/β^2)*M + (F*h)*(β⁻¹)^2 := by rw [div_eq_mul_inv,inv_pow]; ring
  rw [split] at supineq
  have close : κ*h/2*M ≤ 4*(F*h) := by
    linarith only [supineq,mul_le_mul_of_nonneg_right gap mp,mul_le_mul_of_nonneg_left inv2 (mul_nonneg fp hp.le)]
  intro y
  apply (cap y).trans
  apply (le_div_iff₀ κp).mpr
  apply le_of_mul_le_mul_left (a := h) _ hp
  linarith only [close,show F = Q*(1+ℓ)^3 from rfl]

/-- The inherited collar graph and all of its physical witnesses, with
uniform order-two estimates on the completed strip and on the entire base. -/
structure uniformSecondGraph (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d ν h A κ C C₂ Q ℓ : ℝ) (a1 : 1 ≤ A) (χ : Plane → ℝ) (E : ℝ → Plane ≃ₜ Plane)
    (P : Plane → ℝ → ℝ) (D : (Plane × ℝ) ≃ₜ (Plane × ℝ)) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  graph : collarSecondGraph T J φ U w d ν h A κ C C₂ ℓ a1 χ E P D S e
  gap : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h)
  completed : stripSecond (fun t => E t.2 t.1) (fun t => P t.1 t.2) A ν h Q
  forcing : ∀ z a b, |secondJetForcing (fun t => E t.2 t.1) (fun t => P t.1 t.2)
    (z,S z) (fderiv ℝ S z) (fderiv ℝ S (e z)) a b| ≤ Q*(1+ℓ)^3*h*‖a‖*‖b‖
  hessian : ∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ 8*Q*(1+ℓ)^3/κ

/-- Common constants on the independent positive radius and step intervals, for
both original oriented collars. The same field box supplies all of the jets. -/
theorem uniform_invariant_graph_hessian (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ C₂ > (0:ℝ), ∃ Q > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∀ w,
        ∃ E P D S e, uniformSecondGraph (F.atParam θ) J (φ J) U w d (r^2) h A κ C C₂ Q ℓ
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D S e := by
  obtain ⟨R,rp,H,hp,κ,kp,_,_,A,ap,U,φ,valid,h4,ke,d8,ka,crit,_,win,dom,
    ⟨d,K,η,B,W,geo⟩,normal⟩ := uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  obtain ⟨C₂,c₂p,second⟩ := uniform_divided_transverse_second hΩ hn geo valid d8
  obtain ⟨Kχ,χp,χ,cut⟩ := uniform_chart_cutoff valid
  obtain ⟨M,mp,increments⟩ := uniform_buffered_increments hΩ hn geo valid d8 a1 kp.le
  obtain ⟨Z₂,z₂1,cutoffJets⟩ := cutoff_second_budget (A := A) cut
  let Q := (1+9*Z₂)*M
  have qp : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨Z,z1,zb⟩ := normal_taper_bound a1
  let C := 1+C₀*(Kχ+1)+(1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀)+(Z+1)*C₀
  have hb₁ : 0 ≤ C₀*(Kχ+1) := by positivity
  have hb₂ : 0 ≤ (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀) := by positivity
  have hb₃ : 0 ≤ (Z+1)*C₀ := by positivity
  have Cp : 0 < C := by dsimp [C]; linarith only [hb₁,hb₂,hb₃]
  let ℓ := max 1 ℓ₀+2*C/κ
  have large : max 1 ℓ₀ < ℓ := lt_add_of_pos_right _ (by positivity)
  have lp : 0 ≤ ℓ := (by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans large.le)
  have slack : 2*C ≤ κ*ℓ := by
    dsimp only [ℓ]
    rw [mul_add κ (max 1 ℓ₀),show κ*(2*C/κ) = 2*C by field_simp]
    linarith only [mul_nonneg kp.le ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left 1 ℓ₀))]
  let R' := min R (min 1 (κ/(28*C*(1+ℓ))))
  let H' := min H (min (1/(2*κ)) (1/(8*(C+3))))
  have rp' : 0 < R' := lt_min rp (lt_min zero_lt_one (by positivity))
  have hp' : 0 < H' := lt_min hp (lt_min (by positivity) (by positivity))
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',rp',H',hp',κ,kp,C,Cp,C₂,c₂p,Q,qp,ℓ,large,A,ap,U,φ,d,geo.field.radius_pos,χ,
    valid,geo.region,crit,fun J hj r hr => win J hj r (radius hr),fun r hr => dom r (radius hr),?_⟩
  intro J hJ θ r hr h hh w
  have hH := hh.2.trans (min_le_left .. : H' ≤ H)
  have hh₀ : h ∈ Icc 0 H := ⟨hh.1.le,hH⟩
  have νb : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,(geo.radii r (radius hr)).1⟩
  have caps := hh.2.trans (min_le_right .. : H' ≤ min (1/(2*κ)) (1/(8*(C+3))))
  have budget : (C+3)*h ≤ 1/8 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 8*(C+3))).mp
      (caps.trans (min_le_right ..))
    linarith only [bound]
  have kh : C*h*r^2 ≤ 1/8 :=
    (mul_le_of_le_one_right (mul_nonneg Cp.le hh.1.le) νb.2).trans (by linarith only [budget,hh.1.le])
  have localJets := cells J hJ θ r (radius hr) h hh₀ w
  have onBox (z) (hz : z ∈ chartRectangle U) (v) (hv : |v| ≤ A+1) :=
    localJets z (abs_le.mpr hz.1) hz.2 v hv
  obtain ⟨E,P,base,formula⟩ := complete_base_chart_with_formula a1 hh.1.le νb.1 kp.le χp.le
    (by linarith : 0 ≤ Z) cp.le Cp.le (cut w) geo.region zb
    (by dsimp [C]; linarith only [hb₂,hb₃]) (by dsimp [C]; linarith only [hb₁,hb₃])
    (by linarith only [kh]) (hH.trans h4) (by linarith only [ke,d8]) ka
    (fun z hx hl v hv => (localJets z hx hl v hv).1) (normal J hJ θ r (radius hr) h hh₀ w)
  obtain ⟨regE,regP,vertical⟩ := joint_cutoff_coordinates a1 (mul_nonneg (mul_nonneg cp.le hh.1.le) νb.1)
    (by linarith : 0 ≤ Z) (cut w) zb base formula onBox
  have cap : (Z+1)*(C₀*h*r^2) ≤ C*h*r^2 := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hb₁,hb₂]) hh.1.le) νb.1
  obtain ⟨D,c⟩ := couple_chart a1 hh.1.le kp.le Cp.le νb budget base formula regE regP
    (fun z v u => (vertical z v u).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _)))
  have full := c.strip_second (cut w) mp.le hh.1.le νb.1 (zero_le_one.trans z₂1)
    (cutoffJets w) (increments J hJ θ r (radius hr) h hh₀ w)
  have jets : rawSecondOnBox (F.atParam θ) J (φ J) U w d (r^2) h A C₂ :=
    second J hJ θ r (radius hr) h hh₀ w
  have gsmall : κ*h ≤ 1/2 := by
    have cap := (le_div_iff₀ (by positivity : 0 < 2*κ)).mp (caps.trans (min_le_left ..))
    linarith only [cap]
  have bound := hr.2.trans (min_le_right .. : R' ≤ min 1 (κ/(28*C*(1+ℓ))))
  have r1 := bound.trans (min_le_left ..)
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left r1 hr.1.le]
  have cr := (le_div_iff₀ (by positivity : 0 < 28*C*(1+ℓ))).mp (r2.trans (bound.trans (min_le_right ..)))
  let k := C*h*r^2
  let m := 1-κ*h
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg Cp.le hh.1.le) (sq_nonneg r)
  have m0 : 0 ≤ m := by dsimp [m]; linarith only [gsmall]
  have budget : k*(1+ℓ) ≤ κ*h/28 := by
    dsimp [k]; linarith only [mul_le_mul_of_nonneg_right cr hh.1.le]
  have rates := closing_gap k0 lp (mul_nonneg kp.le hh.1.le) gsmall budget
    (show C*h ≤ κ*h*ℓ/2 by linarith only [mul_le_mul_of_nonneg_right slack hh.1.le])
  have steps (S : Plane → ℝ) := c.graphBlocks.regraph k0 m0 lp
    (by linarith only [rates.small] : k*(1+ℓ) < 1) rates.cone (S := S)
  have contraction : m+ℓ*k < 1 := by linarith only [rates.normal,mul_pos kp hh.1]
  obtain ⟨S,slope,strip,fixed,unique⟩ := invariant_of_graph_steps
    ((by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans ap.le)) lp hh.1.le
    (add_nonneg m0 (mul_nonneg lp k0)) contraction (fun z => (c.fixed.normal.2.2.2 z).2.2.2) steps
  obtain ⟨e,step⟩ := steps S slope
  obtain ⟨c1,tangent,_,bound⟩ := c.invariant_graph_c1 rates step slope fixed hh.1 kp Cp.le (sq_nonneg r) lp
  have boundℓ (z) := (bound z).trans (min_le_left ..)
  have reg := GraphTangent.graph_c2 c (cut w) rates step c1 tangent boundℓ hh.1 kp Cp.le (sq_nonneg r)
    (zero_lt_one.trans_le ((le_max_left ..).trans large.le))
  let T := fun t : Plane × ℝ => E t.2 t.1
  let V := fun t : Plane × ℝ => P t.1 t.2
  have eq : (D : _ → _) = fun t => (T t,V t) := funext fun t => c.forward t.1 t.2
  have ambient := c.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  have fw (z) : e z = T (z,S z) := step.inverse.forward z
  have inv (z) : S (e z) = V (z,S z) := by rw [fw]; exact fixed.2.1 z
  have law := invariantSecondJet_of_invariance ambient.fst ambient.snd reg fw inv
  have curvature := c.uniform_graph_curvature (cut w) full rates step fixed reg boundℓ law hh.1 kp Cp.le qp.le νb
  refine ⟨E,P,D,S,e,⟨?_,rates,full,fun z a b => full.forcing (fixed.1 z) νb.2 hh.1.le qp.le
    (boundℓ z) (boundℓ (e z)) a b,curvature⟩⟩
  refine ⟨c,step,strip,fixed,unique,reg,⟨_,by positivity,curvature⟩,
    bound,law,jets,?_⟩
  intro z hz
  have near := (cut w).collar_base hz
  have phys := c.transverse_at_graph (cut w) jets near (fixed.1 z)
  obtain ⟨p,branchEq,fw',back,height⟩ := c.graph_agreement step.inverse z near ((fixed.1 z).trans (by linarith))
  have link : imageGraph P S e (p.1,z.2) = S (p.1,z.2) := by
    rw [← fw',imageGraph_at,step.inverse.forward,fixed.2.1]
  rw [link] at height
  change S (p.1,z.2) = (p.2-φ J p.1)/r^2 at height
  have value : (p.1,φ J p.1+r^2*S (p.1,z.2)) = p := Prod.ext rfl
    (by linarith only [(eq_div_iff (pow_ne_zero 2 hr.1.ne')).mp height])
  have cx := (collar_near valid.1 w hz.1).1
  have graphReg := ((geo.graph J hJ z.1 (cx.trans (by linarith only [valid.1]))).2.2.1).of_le (show (2:ℕ∞ω) ≤ ω by simp)
  have heightReg := (graphReg.comp z contDiffAt_fst).add (reg.contDiffAt.const_smul (r^2))
  refine ⟨heightReg,by rw [fw'],by simpa only [fw'] using back,?_,phys,?_⟩
  · intro q
    rw [fw']
    exact (branchEq q).trans (by rw [value])
  intro a b ha hb bx
  exact phys.graph_forcing (T := T) (fun t => by change (E t.2 t.1).2 = _; rw [c.fixed.cutoff])
    ambient.fst.contDiffAt (boundℓ z) (boundℓ (e z)) ⟨sq_nonneg r,r2.trans r1⟩ hh.1.le c₂p.le ha hb bx

end
end RKPilot.SmallStep.CompactFold
