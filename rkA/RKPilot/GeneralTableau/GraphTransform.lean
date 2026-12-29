module
public import RKPilot.GeneralTableau.InvariantGraph

/-! The physical RK graph transform on both oriented collars, with independent upper faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Physical
open scoped ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}
variable {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
variable {d ν h A κ C ℓ : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}

/-- The block estimates for the two coordinates of the very same coupled completion. -/
theorem coupledChart.graphBlocks (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D) :
    GraphBlocks E P (C*h*ν) (C*h) (1-κ*h) :=
  ⟨c.fixed.base_secant,c.base_height,c.fixed.normal_secant,fun z => (c.fixed.normal.2.2.2 z).2.2.1⟩

/-- Rate estimates from the unnumbered displays before (S2.16), where the
normal gap is g = κh. The last field concerns the scalar multipliers. -/
structure ClosingGap (k b m ℓ g : ℝ) : Prop where
  scale : k*(1+ℓ) ≤ g/28
  gap_cap : g ≤ 1/2
  small : k*(1+ℓ) ≤ 1/2
  cone : b+m*ℓ ≤ ℓ*(1-k*(1+ℓ))
  normal : m+ℓ*k ≤ 1-3*g/4
  powers : ∀ j : ℕ, j ≤ 7 → (m+ℓ*k)/(1-k*(1+ℓ))^j ≤ 1-g/2

private theorem closing_gap {k b g ℓ : ℝ} (kp : 0 ≤ k) (lp : 0 ≤ ℓ) (gp : 0 ≤ g)
    (gsmall : g ≤ 1/2) (base : k*(1+ℓ) ≤ g/28) (normalBase : b ≤ g*ℓ/2) :
    ClosingGap k b (1-g) ℓ g := by
  let u := k*(1+ℓ)
  have up : 0 ≤ u := by dsimp [u]; positivity
  have small : u ≤ 1/2 := by linarith only [base,gsmall]
  have cost : ℓ*k ≤ u := by dsimp [u]; linarith only [kp]
  have normal : (1-g)+ℓ*k ≤ 1-3*g/4 := by linarith only [cost,base,gp]
  refine ⟨base,gsmall,small,?_,normal,?_⟩
  · linarith only [normalBase,mul_le_mul_of_nonneg_left base lp,mul_nonneg lp gp]
  intro j hj
  have j7 : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  have bern := one_add_mul_sub_le_pow (by linarith only [small] : -(1:ℝ) ≤ 1-u) j
  have den : 1-g/4 ≤ (1-u)^j := by
    linarith only [bern,mul_le_mul_of_nonneg_right j7 up,base]
  apply (div_le_iff₀ (pow_pos (by linarith only [small] : 0 < 1-u) j)).mpr
  have rate := mul_le_mul_of_nonneg_left den (by linarith only [gsmall] : 0 ≤ 1-g/2)
  nlinarith only [normal,rate,sq_nonneg g]

/-- At every positive differentiability order up to infinity the graph base,
its inverse and the graph image inherit the regularity of the input graph. -/
theorem coupledChart.graph_regularity (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} {u : ℝ} (s : GraphInverse E S u e)
    (up : 0 ≤ u) (small : u ≤ 1/2) {j : ℕ∞ω} (hj : j ≠ 0) (order : j ≤ ∞)
    (reg : ContDiff ℝ j S) :
    ContDiff ℝ j (e : Plane → Plane) ∧ ContDiff ℝ j (e.symm : Plane → Plane) ∧
      ContDiff ℝ j (imageGraph P S e) := by
  have joint := (c.smooth.of_le order).comp (contDiff_id.prodMk reg)
  have eq : (e : Plane → Plane) = fun z => (D (z,S z)).1 :=
    funext fun z => by rw [s.forward,c.forward]; rfl
  have fwd : ContDiff ℝ j (e : Plane → Plane) := eq ▸ joint.fst
  have inv := s.contDiff_symm up small hj fwd
  have normal : (fun z => (D (z,S z)).2) = fun z => P z (S z) := funext fun z => by rw [c.forward]
  have normalReg : ContDiff ℝ j (fun z => P z (S z)) := normal ▸ joint.snd
  exact ⟨fwd,inv,normalReg.comp inv⟩

/-- First-order closing gap in secant form for a Lipschitz input graph. -/
theorem coupledChart.graph_first_slope (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h)) (ch : 0 ≤ C*h)
    (vp : 0 ≤ ν) (mp : 0 ≤ 1-κ*h) (lp : 0 ≤ ℓ) {M : ℝ} (M0 : 0 ≤ M)
    (slope : graphSlope M S) : graphSlope ((1-κ*h/2)*M+2*C*h) (imageGraph P S e) := by
  let k := C*h*ν
  let m := 1-κ*h
  let β := 1-k*(1+ℓ)
  have bp : 1/2 ≤ β := by dsimp [β,k]; linarith only [rates.small]
  have bpos : 0 < β := by linarith only [bp]
  have num : 0 ≤ C*h+m*M := add_nonneg ch (mul_nonneg mp M0)
  have sec (z x : Plane) :
      |imageGraph P S e z-imageGraph P S e x| ≤ ((C*h+m*M)/β)*‖z-x‖ := by
    apply (c.graphBlocks.image_secant mp slope e z x).trans
    calc
      _ = ((C*h+m*M)/β)*(β*‖e.symm z-e.symm x‖) := by rw [← mul_assoc,div_mul_cancel₀ _ bpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (step.inverse.lower z x) (div_nonneg num bpos.le)
  have normal : m/β ≤ 1-κ*h/2 := by
    have one := rates.powers 1 (by decide)
    rw [pow_one] at one
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg lp (mul_nonneg ch vp))) bpos.le).trans one
  have force : C*h/β ≤ 2*(C*h) := (div_le_iff₀ bpos).mpr
    (by linarith only [mul_le_mul_of_nonneg_left bp ch])
  intro z x
  apply (sec z x).trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
  calc
    (C*h+m*M)/β = (m/β)*M+C*h/β := by ring
    _ ≤ (1-κ*h/2)*M+2*C*h := by linarith only [mul_le_mul_of_nonneg_right normal M0,force]

/-- Order one of (S2.16) for graph iteration, with O(h) base-to-normal forcing. -/
theorem coupledChart.graph_first_derivative (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h)) (ch : 0 ≤ C*h)
    (vp : 0 ≤ ν) (mp : 0 ≤ 1-κ*h) (lp : 0 ≤ ℓ) {M : ℝ} (M0 : 0 ≤ M)
    (diff : Differentiable ℝ S) (bound : ∀ z, ‖fderiv ℝ S z‖ ≤ M) (y : Plane) :
    ‖fderiv ℝ (imageGraph P S e) y‖ ≤ (1-κ*h/2)*M+2*C*h := by
  have slope : graphSlope M S := fun z x =>
    (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun t _ => diff t) (fun t _ => bound t) (mem_univ x) (mem_univ z)
  have rate := c.graph_first_slope step rates ch vp mp lp M0 slope
  have pos : 0 ≤ (1-κ*h/2)*M+2*C*h := by
    have hb : 0 ≤ 1-κ*h/2 := by linarith only [rates.gap_cap]
    linarith only [mul_nonneg hb M0,ch]
  exact norm_fderiv_le_of_lip' ℝ pos (Filter.Eventually.of_forall fun z => rate z y)

/-- The predecessor and output graph are evaluated at the abscissa of the
continued RK branch. The preserved coordinate is the original detuning L. -/
theorem coupledChart.graph_agreement (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} {u : ℝ} (s : GraphInverse E S u e)
    (z : Plane) (hz : z ∈ normalBase U w) (strip : |S z| ≤ A+1/4) :
    ∃ p, (∀ b, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (chartInput φ ν (S z) z) b ↔ b = p) ∧
      e z = (p.1,z.2) ∧ e.symm (p.1,z.2) = z ∧ imageGraph P S e (p.1,z.2) = dividedHeight φ ν p := by
  obtain ⟨p,physical,atBase,atHeight⟩ := c.fixed.agreement z hz (S z) strip
  have eq := (s.forward z).trans atBase
  exact ⟨p,physical,eq,eq ▸ e.symm_apply_apply z,eq ▸ (imageGraph_at z).trans atHeight⟩

theorem coupledChart.graph_zero (c : coupledChart T J φ U w d ν 0 A κ C a1 χ E P D) (kp : 0 ≤ κ)
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} {u : ℝ} (s : GraphInverse E S u e) (z : Plane) :
    e z = z ∧ e.symm z = z ∧ imageGraph P S e z = S z := by
  have fw (x : Plane) : e x = x := by
    rw [s.forward,baseOnGraph,c.fixed.cutoff]
    simp [chartOutput,stepOutput,chartInput,liftHeight]
  have back : e.symm z = z := (fw _).symm.trans (e.apply_symm_apply z)
  have atZero := (c.normal_formula z).1 0 (by rw [abs_zero]; linarith)
  have p0 : P z 0 = 0 := by simpa [chartOutput,stepOutput,chartInput,liftHeight,dividedHeight] using atZero
  have inc := normal_increment_secant ((c.fixed.normal.2.2.2 z).1.differentiable (by decide))
    (c.fixed.normal.2.2.2 z).2.1 le_rfl kp (S z) 0
  have height : P z (S z) = S z := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [p0] using inc))
  exact ⟨fw z,back,by simpa only [imageGraph,back] using height⟩

/-- Uniform construction for an arbitrarily prescribed finite slope budget.
At h=0 the inverse and one-step estimates still apply. Uniqueness of the
invariant strip graph uses h>0. -/
theorem uniform_graph_transform (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = Metric.ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
        let k := C*h*r^2
        let m := 1-κ*h
        ClosingGap k (C*h) m ℓ (κ*h) ∧
        ∃ E P D, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D ∧
          (∀ S : Plane → ℝ, graphSlope ℓ S → ∃ e, GraphStep E P k m ℓ S e) ∧
          (0 < h → ∃ S : Plane → ℝ, graphSlope ℓ S ∧ (∀ z, |S z| ≤ A-h) ∧
            invariantStripGraph E P A S ∧ ∀ Q, invariantStripGraph E P A Q → Q = S) := by
  obtain ⟨R,rp,H,hp,κ,kp,_,_,C,cp,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,cut,win,dom,family⟩ :=
    uniform_coupled_inverse hΩ hn F CW A₀
  let ℓ := max 1 ℓ₀+2*C/κ
  have large : max 1 ℓ₀ < ℓ := lt_add_of_pos_right _ (by positivity)
  have lp : 0 ≤ ℓ := (by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans large.le)
  have slack : 2*C ≤ κ*ℓ := by
    dsimp [ℓ]
    rw [mul_add,show κ*(2*C/κ) = 2*C by field_simp]
    linarith only [mul_nonneg kp.le ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left 1 ℓ₀))]
  let R' := min R (min 1 (κ/(28*C*(1+ℓ))))
  let H' := min H (1/(2*κ))
  have rp' : 0 < R' := lt_min rp (lt_min zero_lt_one (by positivity))
  have hp' : 0 < H' := lt_min hp (by positivity)
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',rp',H',hp',κ,kp,C,cp,ℓ,large,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,cut,
    fun J hj r hr => win J hj r (radius hr),fun r hr => dom r (radius hr),?_⟩
  intro J hJ θ r hr h hh w
  obtain ⟨_,_,_,E,P,D,c⟩ := family J hJ θ r (radius hr) h ⟨hh.1,hh.2.trans (min_le_left ..)⟩ w
  have gsmall : κ*h ≤ 1/2 := by
    have cap := (le_div_iff₀ (by positivity : 0 < 2*κ)).mp (hh.2.trans (min_le_right .. : H' ≤ 1/(2*κ)))
    linarith only [cap]
  have bound := hr.2.trans (min_le_right .. : R' ≤ min 1 (κ/(28*C*(1+ℓ))))
  have r1 := bound.trans (min_le_left ..)
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left r1 hr.1.le]
  have cr := (le_div_iff₀ (by positivity : 0 < 28*C*(1+ℓ))).mp (r2.trans (bound.trans (min_le_right ..)))
  let k := C*h*r^2
  let m := 1-κ*h
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg cp.le hh.1) (sq_nonneg r)
  have m0 : 0 ≤ m := by dsimp [m]; linarith only [gsmall]
  have budget : k*(1+ℓ) ≤ κ*h/28 := by
    dsimp [k]; linarith only [mul_le_mul_of_nonneg_right cr hh.1]
  have rates := closing_gap k0 lp (mul_nonneg kp.le hh.1) gsmall budget
    (show C*h ≤ κ*h*ℓ/2 by linarith only [mul_le_mul_of_nonneg_right slack hh.1])
  have steps (S : Plane → ℝ) := c.graphBlocks.regraph k0 m0 lp
    (by linarith only [rates.small] : k*(1+ℓ) < 1) rates.cone (S := S)
  refine ⟨rates,E,P,D,c,steps,fun pos => ?_⟩
  apply invariant_of_graph_steps ((by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans ap.le))
    lp hh.1 (add_nonneg m0 (mul_nonneg lp k0)) _ (fun z => (c.fixed.normal.2.2.2 z).2.2.2) steps
  linarith only [rates.normal,mul_pos kp pos]

end
end RKPilot.SmallStep.CompactFold
