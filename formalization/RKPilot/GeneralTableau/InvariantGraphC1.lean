module
public import RKPilot.GeneralTableau.GraphTangent

/-! Identification of the continuous tangent section with the derivative of the
invariant strip height, jointly in the two physical base variables. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Physical
open scoped Topology ContDiff
noncomputable section

namespace GraphTangent
variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {S : Plane → ℝ}
variable {e : Plane ≃ₜ Plane} {H : Plane → Plane →L[ℝ] ℝ} {ℓ k b m : ℝ}

/-- Subtracting the target plane kills the linear part along the source
plane. Moving vertically from that affine plane to the true graph costs N
times the source error. All remainders here are at a single source point. -/
private theorem transport_error (B : GraphBlocks E P k b m) (lp : 0 ≤ ℓ)
    (base : Differentiable ℝ (fun p : Plane × ℝ => E p.2 p.1))
    (normal : Differentiable ℝ (fun p : Plane × ℝ => P p.1 p.2))
    (fw : ∀ z, e z = E (S z) z) (fixed : ∀ z, S (e z) = P z (S z))
    (bound : ∀ z, ‖H z‖ ≤ ℓ)
    (compat : invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e H)
    (z : Plane) {ε : ℝ} (εp : 0 < ε) :
    ∀ᶠ t in 𝓝 z, |S (e t)-S (e z)-H (e z) (e t-e z)| ≤
      (m+ℓ*k)*|S t-S z-H z (t-z)| + ε*‖t-z‖ := by
  let a := fun t => H z t + (S z-H z z)
  have az : a z = S z := by dsimp [a]; abel
  let test := fun t : Plane => (t,a t)
  have dt : HasFDerivAt test (graphPlane (H z)) z :=
    (hasFDerivAt_id z).prodMk ((H z).hasFDerivAt.add_const _)
  have atZ : test z = (z,S z) := Prod.ext rfl az
  let T := fun p : Plane × ℝ => E p.2 p.1
  let V := fun p : Plane × ℝ => P p.1 p.2
  let residual := fun t v => V (t,v) - H (e z) (T (t,v))
  have cancel : HasFDerivAt (fun t => residual t (a t)) (0 : Plane →L[ℝ] ℝ) z := by
    have dV := ((normal (test z)).hasFDerivAt.comp z dt)
    have dT := ((base (test z)).hasFDerivAt.comp z dt)
    have d := dV.sub ((H (e z)).hasFDerivAt.comp z dT)
    change HasFDerivAt (fun t => residual t (a t))
      ((fderiv ℝ V (test z)).comp _ - (H (e z)).comp ((fderiv ℝ T (test z)).comp _)) z at d
    rwa [atZ,compat z,sub_self] at d
  have vertical (t : Plane) :
      |residual t (S t)-residual t (a t)| ≤ (m+ℓ*k)*|S t-a t| := by
    have ht := (H (e z)).le_of_opNorm_le (bound _) (E (S t) t-E (a t) t)
    have hb := ht.trans (mul_le_mul_of_nonneg_left (B.height t (S t) (a t)) lp)
    have eq : residual t (S t)-residual t (a t) =
        (P t (S t)-P t (a t))-H (e z) (E (S t) t-E (a t) t) := by
      dsimp [residual,V,T]
      rw [map_sub]
      abel
    rw [eq]
    exact (abs_sub ..).trans ((add_le_add (B.normalHeight t (S t) (a t)) hb).trans_eq (by ring))
  have remainder := Asymptotics.isLittleO_iff.mp cancel.isLittleO εp
  filter_upwards [remainder] with t ht
  have small : |residual t (a t)-residual z (S z)| ≤ ε*‖t-z‖ := by
    simpa only [zero_apply,sub_zero,az,Real.norm_eq_abs] using ht
  have eq : S (e t)-S (e z)-H (e z) (e t-e z) = residual t (S t)-residual z (S z) := by
    dsimp [residual,V,T]
    rw [map_sub,fixed,fixed,fw t,fw z]
    abel
  rw [eq,show S t-S z-H z (t-z) = S t-a t by dsimp [a]; rw [map_sub]; abel]
  exact (abs_sub_le _ (residual t (a t)) _).trans (add_le_add (vertical t) small)

/-- Pull a local secant estimate back through finitely many actual graph
predecessors. The depth is chosen before the neighborhood of the target. -/
theorem hasFDerivAt_of_invariantTangent (B : GraphBlocks E P k b m)
    (base : Differentiable ℝ (fun p : Plane × ℝ => E p.2 p.1))
    (normal : Differentiable ℝ (fun p : Plane × ℝ => P p.1 p.2))
    {u : ℝ} (inv : GraphInverse E S u e) (fixed : ∀ z, S (e z) = P z (S z))
    (slope : graphSlope ℓ S) (bound : ∀ z, ‖H z‖ ≤ ℓ)
    (compat : invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e H)
    (kp : 0 ≤ k) (mp : 0 ≤ m) (lp : 0 ≤ ℓ) (gap : m+ℓ*k < 1-u) :
    ∀ z, HasFDerivAt S (H z) z := by
  let N := m+ℓ*k
  let β := 1-u
  have np : 0 ≤ N := add_nonneg mp (mul_nonneg lp kp)
  have bp : 0 < β := np.trans_lt gap
  let q := (1+N/β)/2
  have q0 : 0 < q := by dsimp [q]; positivity
  have q1 : q < 1 := by
    have := (div_lt_one bp).mpr gap
    dsimp [q]; linarith
  have slack : 0 < q*β-N := by
    dsimp [q]
    nlinarith only [div_mul_cancel₀ N bp.ne',gap]
  let error := fun z t => |S t-S z-H z (t-z)|
  let near := fun M : ℝ => ∀ z, ∀ᶠ t in 𝓝 z, error z t ≤ M*‖t-z‖
  have improve {M : ℝ} (pos : 0 < M) (old : near M) : near (q*M) := by
    intro y
    let z := e.symm y
    have ey : e z = y := e.apply_symm_apply y
    have step := transport_error B lp base normal inv.forward fixed bound compat z
      (mul_pos slack pos)
    have localBound : ∀ᶠ x in 𝓝 z, error (e z) (e x) ≤ q*M*‖e x-e z‖ := by
      filter_upwards [step,old z] with x hx hs
      have lower : β*‖x-z‖ ≤ ‖e x-e z‖ := by simpa only [e.symm_apply_apply] using inv.lower (e x) (e z)
      calc
        error (e z) (e x) ≤ N*error z x + (q*β-N)*M*‖x-z‖ := hx
        _ ≤ N*(M*‖x-z‖) + (q*β-N)*M*‖x-z‖ := by gcongr
        _ = q*M*(β*‖x-z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lower (mul_nonneg q0.le pos.le)
    simpa only [ey,e.apply_symm_apply] using e.symm.continuous.continuousAt.tendsto.eventually localBound
  let M := 1+2*ℓ
  have pos : 0 < M := by dsimp [M]; positivity
  have init : near M := by
    intro z
    apply Eventually.of_forall
    intro t
    exact (abs_sub ..).trans ((add_le_add (slope t z) ((H z).le_of_opNorm_le (bound z) (t-z))).trans
      (by dsimp [M]; linarith only [norm_nonneg (t-z)]))
  have iter (n : ℕ) : near (q^n*M) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using init
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact improve (mul_pos (pow_pos q0 n) pos) ih
  intro z
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε εp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos εp pos) q1
  have h := (lt_div_iff₀ pos).mp hn
  filter_upwards [iter n z] with t ht using ht.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

end GraphTangent

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {T : Table n} {J : Data ρ}
variable {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {d ν h A κ C ℓ : ℝ}
variable {a1 : 1 ≤ A} {χ : Plane → ℝ} {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
variable {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)} {e : Plane ≃ₜ Plane} {S : Plane → ℝ}

/-- Order one of (S2.16) for the invariant graph. The supremum is over the
entire joint base. Its estimate cancels the positive step exactly. -/
theorem coupledChart.invariant_graph_c1 (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (slope : graphSlope ℓ S)
    (fixed : invariantStripGraph E P A S) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C)
    (vp : 0 ≤ ν) (lp : 0 ≤ ℓ) :
    ContDiff ℝ 1 S ∧
      invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e (fderiv ℝ S) ∧
      let M := ⨆ z, ‖fderiv ℝ S z‖
      let β := 1-C*h*ν*(1+ℓ)
      let N := 1-κ*h+ℓ*(C*h*ν)
      M ≤ (N/β)*M+2*C*h ∧ ∀ z, ‖fderiv ℝ S z‖ ≤ min ℓ (4*C/κ) := by
  have ch := mul_nonneg cp hp.le
  have k0 := mul_nonneg ch vp
  have m0 : 0 ≤ 1-κ*h := by linarith only [rates.gap_cap]
  have gap : (1-κ*h)+ℓ*(C*h*ν) < 1-(C*h*ν)*(1+ℓ) := by
    linarith only [rates.normal,rates.scale,mul_pos κp hp]
  have eq : (D : Plane × ℝ → Plane × ℝ) = fun p => (E p.2 p.1,P p.1 p.2) :=
    funext fun ⟨z,v⟩ => c.forward z v
  have reg := c.smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at reg
  have lip : LipschitzWith ⟨ℓ,lp⟩ S := LipschitzWith.of_dist_le_mul fun z x => by
    change |S z-S x| ≤ ℓ*dist z x
    rw [dist_eq_norm]
    exact slope z x
  have fw (z) : S (e z) = P z (S z) := by rw [step.inverse.forward]; exact fixed.2.1 z
  obtain ⟨H,cont,bound,compat⟩ := GraphTangent.exists_section c.graphBlocks reg.fst reg.snd
    lip.continuous e k0 ch m0 lp rates.cone (by linarith only [gap])
  have derivative := GraphTangent.hasFDerivAt_of_invariantTangent c.graphBlocks
    (reg.fst.differentiable one_ne_zero) (reg.snd.differentiable one_ne_zero)
    step.inverse fw slope bound compat k0 m0 lp gap
  have diff : Differentiable ℝ S := fun z => (derivative z).differentiableAt
  have dH : fderiv ℝ S = H := funext fun z => (derivative z).fderiv
  have c1 := contDiff_one_iff_fderiv.mpr ⟨diff,dH ▸ cont⟩
  have cone (z) : ‖fderiv ℝ S z‖ ≤ ℓ := dH ▸ bound z
  let M := ⨆ z, ‖fderiv ℝ S z‖
  have bdd : BddAbove (range fun z => ‖fderiv ℝ S z‖) :=
    ⟨ℓ,by rintro _ ⟨z,rfl⟩; exact cone z⟩
  have point (z) : ‖fderiv ℝ S z‖ ≤ M := le_ciSup bdd z
  have M0 := (norm_nonneg _).trans (point 0)
  have image : imageGraph P S e = S := funext fun y => by
    simpa only [imageGraph,e.apply_symm_apply] using (fw (e.symm y)).symm
  let β := 1-C*h*ν*(1+ℓ)
  let N := 1-κ*h+ℓ*(C*h*ν)
  have half : 1/2 ≤ β := by dsimp [β]; linarith only [rates.small]
  have βp : 0 < β := by linarith only [half]
  have slopeM : graphSlope M S := fun z t =>
    (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun p _ => diff p) (fun p _ => point p) (mem_univ t) (mem_univ z)
  let K := (C*h+(1-κ*h)*M)/β
  have Kp : 0 ≤ K := div_nonneg (add_nonneg ch (mul_nonneg m0 M0)) βp.le
  have sharpSlope (z t : Plane) : |S z-S t| ≤ K*‖z-t‖ := by
    have sec := c.graphBlocks.image_secant m0 slopeM e z t
    rw [image] at sec
    have lower := mul_le_mul_of_nonneg_left (step.inverse.lower z t) Kp
    change K*(β*‖e.symm z-e.symm t‖) ≤ _ at lower
    dsimp only [K] at lower
    rw [← mul_assoc,div_mul_cancel₀ _ βp.ne'] at lower
    exact sec.trans lower
  have best : M ≤ K := ciSup_le fun z => norm_fderiv_le_of_lip' ℝ Kp
    (Filter.Eventually.of_forall fun t => sharpSlope t z)
  have force : C*h/β ≤ 2*(C*h) := (div_le_iff₀ βp).mpr
    (by linarith only [mul_le_mul_of_nonneg_left half ch])
  have coeff : (1-κ*h)/β ≤ N/β :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg lp k0)) βp.le
  have recur : M ≤ (N/β)*M+2*C*h := best.trans (calc
    K = ((1-κ*h)/β)*M+C*h/β := by dsimp [K]; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right coeff M0,force])
  have rate : N/β ≤ 1-κ*h/2 := by simpa only [pow_one] using rates.powers 1 (by decide)
  have relaxed := recur.trans (add_le_add (mul_le_mul_of_nonneg_right rate M0) (le_refl (2*C*h)))
  have cap : M ≤ 4*C/κ := by
    apply (le_div_iff₀ κp).mpr
    by_contra! excess
    linarith only [mul_pos (sub_pos.mpr excess) hp,relaxed]
  exact ⟨c1,dH ▸ compat,recur,fun z => le_min (cone z) ((point z).trans cap)⟩

/-- The graph and the chart are the witnesses of `uniform_graph_transform`.
The positive radius and step ranges are independent. The endpoint identity
evaluates this same differentiable graph at the continued physical RK output. -/
theorem uniform_invariant_graph_c1 (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ,
      U.valid ∧ U.stageRegion = Metric.ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∀ w,
        ∃ E P D S e, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D ∧
        GraphStep E P (C*h*r^2) (1-κ*h) ℓ S e ∧ graphSlope ℓ S ∧ (∀ z, |S z| ≤ A-h) ∧
        invariantStripGraph E P A S ∧ (∀ Q, invariantStripGraph E P A Q → Q = S) ∧
        ContDiff ℝ 1 S ∧ invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e (fderiv ℝ S) ∧
        (let M := ⨆ z, ‖fderiv ℝ S z‖
         let β := 1-C*h*r^2*(1+ℓ)
         let N := 1-κ*h+ℓ*(C*h*r^2)
         M ≤ (N/β)*M+2*C*h) ∧ (∀ z, ‖fderiv ℝ S z‖ ≤ min ℓ (4*C/κ)) ∧
        ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ p,
          (∀ q, branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U.stageRegion
            w.sign h (x,φ J x+r^2*S (x,L)) q ↔ q = p) ∧
          e (x,L) = (p.1,L) ∧ e.symm (p.1,L) = (x,L) ∧ p.2 = φ J p.1+r^2*S (p.1,L) := by
  obtain ⟨R,rp,H,hp,κ,κp,C,cp,ℓ,large,A,ap,U,φ,d,dp,χ,_,_,valid,region,crit,cut,win,_,family⟩ :=
    uniform_graph_transform hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,κ,κp,C,cp,ℓ,large,A,ap,U,φ,d,dp,χ,valid,region,crit,win,?_⟩
  intro J hJ θ r hr h hh w
  obtain ⟨rates,E,P,D,c,steps,selected⟩ := family J hJ θ r hr h ⟨hh.1.le,hh.2⟩ w
  obtain ⟨S,slope,strip,fixed,unique⟩ := selected hh.1
  obtain ⟨e,step⟩ := steps S slope
  have lp : 0 ≤ ℓ := (by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans large.le)
  obtain ⟨c1,tangent,recur,bound⟩ :=
    c.invariant_graph_c1 rates step slope fixed hh.1 κp cp.le (sq_nonneg r) lp
  refine ⟨E,P,D,S,e,c,step,slope,strip,fixed,unique,c1,tangent,recur,bound,?_⟩
  intro x hx L hL
  obtain ⟨p,physical,fw,back,height⟩ := c.graph_agreement step.inverse (x,L)
    ((cut w).collar_base ⟨hx,hL⟩) ((fixed.1 _).trans (by linarith))
  refine ⟨p,physical,fw,back,?_⟩
  have atTarget : imageGraph P S e (p.1,L) = S (p.1,L) := by
    rw [← fw,imageGraph_at,step.inverse.forward,fixed.2.1]
  rw [atTarget] at height
  change S (p.1,L) = (p.2-φ J p.1)/r^2 at height
  linarith only [(eq_div_iff (pow_ne_zero 2 hr.1.ne')).mp height]

end
end RKPilot.SmallStep.CompactFold
