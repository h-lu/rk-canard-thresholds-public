module
public import RKPilot.GeneralTableau.NumericRootCapture

/-! Uniform numerical root on the independent physical-step/radius
rectangle of the frozen original analytic class. The continuous
witness and its root are chosen before the numerical method or step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- For every positive radius, an absolute exponential term is
bounded separately; no factor H² is assigned to arbitrary endpoints. -/
theorem shield_quartic_bound {r d : ℝ} (rp : 0 < r) (dp : 0 < d) :
    Real.exp (-d/r^2) ≤ 2*r^4/d^2 := by
  have z : 0 < d/r^2 := by positivity
  have e := Real.pow_div_factorial_le_exp (d/r^2) z.le 2
  norm_num at e
  have E : 0 < Real.exp (d/r^2) := Real.exp_pos _
  rw [neg_div,Real.exp_neg,← one_div,div_le_iff₀ E]
  have p := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*r^4/d^2 by positivity)
  have eq : 2*r^4/d^2*((d/r^2)^2/2) = 1 := by field_simp [rp.ne',dp.ne']
  rw [eq] at p
  exact p

/-- All reductions needed for the actual comparison and for the
same-window root argument are independent upper faces. In particular
the sign proof does not resolve an exponential error by dividing by h². -/
theorem capture_rectangle {U : Uniform} {R₀ H₀ B K D Kf Bll c V CW : ℝ}
    (valid : U.valid) (Rp : 0 < R₀) (Hp : 0 < H₀)
    (B1 : 1 ≤ B) (K1 : 1 ≤ K) (D0 : 0 ≤ D) (Kf0 : 0 ≤ Kf) (Bll0 : 0 ≤ Bll)
    (cp : 0 < c) (margin : V < 2*c*CW) :
    ∃ R ∈ Ioc 0 R₀, ∃ H ∈ Ioc 0 (min H₀ 1),
      ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H,
      r ≤ 1 ∧ StepSmall B K h ∧ h*normalUpper U K*(1+U.δ/2) ≤ 1 ∧ 3*(h*r) ≤ U.δ/(4*r) ∧
      splitError U B K D Kf r h ≤ (2*c*CW-V)/2*r^4 ∧
      ∃ t > (0:ℝ), 2*t ≤ U.Lhi-U.Llo ∧
        2*splitError U B K D Kf r h/t+4*Bll*r^3*t ≤ (c/2)*r^3 := by
  let A := 2*c*CW-V
  let P := sectionBulk U B K D Kf
  let Q := sectionShield U Kf K
  let κ := shieldDecay U
  let t := min ((U.Lhi-U.Llo)/2) (c/(16*(Bll+1)))
  have Ap : 0 < A := sub_pos.mpr margin
  have dp := valid.1
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  have ⟨P0,Q0⟩ := section_budgets_nonneg U B0 K0 D0 Kf0
  have kp : 0 < κ := by dsimp [κ,shieldDecay,comparisonExponent]; positivity
  have tp : 0 < t := lt_min (half_pos (sub_pos.mpr valid.2.1)) (div_pos cp (by positivity))
  have tcap : 2*t ≤ U.Lhi-U.Llo := by dsimp [t]; linarith only [min_le_left ((U.Lhi-U.Llo)/2) (c/(16*(Bll+1)))]
  have Ns : 0 < normalUpper U K := by unfold normalUpper pointSizeBudget pointTubeBudget detuningWidth; positivity
  let R := min R₀ (min 1 (min (U.δ/12) (min (A*κ^2/(16*(Q+1))) (c*t/(4*(A+1))))))
  let H := min (min H₀ 1) (min (1/(64*B^2*K*(10+4*K))) (min (1/(normalUpper U K*(1+U.δ/2))) (A/(8*(P+1)))))
  have rpos : 0 < R := lt_min Rp (lt_min zero_lt_one
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hpos : 0 < H := lt_min (lt_min Hp zero_lt_one)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨R,⟨rpos,min_le_left ..⟩,H,⟨hpos,min_le_left ..⟩,?_⟩
  intro r hr h hh
  obtain ⟨_,r1,rd,rq,rt⟩ := (by simpa only [R,le_min_iff] using hr.2 :
    r ≤ R₀ ∧ r ≤ 1 ∧ r ≤ U.δ/12 ∧ r ≤ A*κ^2/(16*(Q+1)) ∧ r ≤ c*t/(4*(A+1)))
  obtain ⟨⟨_,h1⟩,hb,hn,hp⟩ := (by simpa only [H,le_min_iff] using hh.2 :
    (h ≤ H₀ ∧ h ≤ 1) ∧ h ≤ 1/(64*B^2*K*(10+4*K)) ∧ h ≤ 1/(normalUpper U K*(1+U.δ/2)) ∧ h ≤ A/(8*(P+1)))
  have small := stepSmall_of_upper B1 K1 hh.1 hb
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right hr.1.le r1]
  have h2 : h^2 ≤ h := by nlinarith only [mul_le_of_le_one_right hh.1.le small.upper]
  have normal : h*normalUpper U K*(1+U.δ/2) ≤ 1 := by
    have e := (le_div_iff₀ (by positivity : 0 < normalUpper U K*(1+U.δ/2))).mp hn
    nlinarith only [e]
  have cap : 3*(h*r) ≤ U.δ/(4*r) := by
    apply (le_div_iff₀ (by have := hr.1; positivity : 0 < 4*r)).mpr
    have b := mul_le_of_le_one_left (sq_nonneg r) small.upper
    nlinarith only [b,r2,rd]
  have bulk : 2*P*h^2 ≤ A/4 := by
    have e := (le_div_iff₀ (by positivity : 0 < 8*(P+1))).mp hp
    nlinarith only [e,mul_le_mul_of_nonneg_left h2 P0,hh.1]
  have shield : 2*Q*Real.exp (-κ/r^2) ≤ A/4*r^2 := by
    have b := mul_le_mul_of_nonneg_left (shield_quartic_bound hr.1 kp) (show 0 ≤ 2*Q by positivity)
    have e := (le_div_iff₀ (by positivity : 0 < 16*(Q+1))).mp rq
    have q : 16*Q*r^2 ≤ A*κ^2 := by
      nlinarith only [e,mul_le_mul_of_nonneg_left r2 Q0,hr.1]
    have c := (div_le_iff₀ (sq_pos_of_pos kp)).mpr (show 4*Q*r^2 ≤ (A/4)*κ^2 by linarith only [q])
    calc
      _ ≤ 2*Q*(2*r^4/κ^2) := b
      _ = (4*Q*r^2/κ^2)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c (sq_nonneg r)
  have err : splitError U B K D Kf r h ≤ A/2*r^4 := by
    change 2*r^2*(P*(h*r)^2+Q*Real.exp (-κ/r^2)) ≤ A/2*r^4
    have b := mul_le_mul_of_nonneg_right bulk (sq_nonneg r)
    have sum : 2*(P*(h*r)^2+Q*Real.exp (-κ/r^2)) ≤ A/2*r^2 := by
      nlinarith only [b,shield]
    nlinarith only [mul_le_mul_of_nonneg_right sum (sq_nonneg r)]
  have der₁ : 2*splitError U B K D Kf r h/t ≤ c/4*r^3 := by
    apply (div_le_iff₀ tp).mpr
    have e := (le_div_iff₀ (by positivity : 0 < 4*(A+1))).mp rt
    have a : A*r ≤ c*t/4 := by nlinarith only [e,hr.1]
    nlinarith only [err,mul_le_mul_of_nonneg_right a (pow_nonneg hr.1.le 3)]
  have der₂ : 4*Bll*r^3*t ≤ c/4*r^3 := by
    have e := (le_div_iff₀ (by positivity : 0 < 16*(Bll+1))).mp
      (min_le_right ((U.Lhi-U.Llo)/2) (c/(16*(Bll+1))))
    have a : 4*Bll*t ≤ c/4 := by nlinarith only [e,tp]
    nlinarith only [mul_le_mul_of_nonneg_right a (pow_nonneg hr.1.le 3)]
  exact ⟨r1,small,normal,cap,err,t,tp,tcap,by linarith only [der₁,der₂]⟩

set_option maxHeartbeats 2300000 in
/-- The original-class actual numerical matching root. It is in the
same window as the independently chosen actual continuous root, is
unique on the entire closed detuning interval, and has positive
physical slope. The displacement bound is absolute and coarser than
Theorem A's signed coefficient law. It retains the actual stopped
chains, real-defect identities, and the separate exponential terminal
bound. No matched-rule hypothesis is introduced. -/
theorem uniform_actual_numeric_matching_root {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ h_f > (0:ℝ), ∃ h₀ ∈ Ioc 0 (min h_f 1),
      ∃ B > (0:ℝ), ∃ Bll > (0:ℝ), ∃ Bm > (0:ℝ), ∃ Bv > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ Bt ≥ (1:ℝ), ∃ Kb ≥ (1:ℝ), ∃ Db ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
        U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
        V < 2*c*CW ∧
        (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
        (∀ J ∈ G, 2*c ≤ slopeCoefficient J) ∧
        (∀ t ≥ 1, ∃ Rₜ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 Rₜ, t ≤ U.δ/(2*r) ∧ coreScale U K t*r < a) ∧
        ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ (Y : Wing → Plane → ℝ) (lamf : ℝ),
          RootedMatchingPair (F.atParam θ₀) J (φ J) U d r h_f C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 h₀,
            ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (aₛ : Wing → ℝ → ℝ)
              (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ) (lamm : ℝ),
              let T := F.atParam θ
              let M := gluedSelection T J (φ J) U d r h S aₛ N
              (∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
                ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                  ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                    ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j) ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ActualPrefixComparison T J U w d r h L Bt Kb Db Kf M (Y w)) ∧
              ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm := by
  obtain ⟨b,Kb,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨Db,Db1,rates⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨Bt,Bt1,tables⟩ := A06.family_bounds F
  let Ω' : Radii := fun i => min (Ω i) (b/8)
  have bp := box.radius_pos
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R₀,R₀p,hf,hfp,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,U,φ,d,dp,θ₀,valid,region,crit,margin,win,dom,coef,core,selected⟩ :=
    uniform_actual_continuous_matching_root smaller hn F A₀ ℓ₀
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have da : d ≤ b/2 := by
    have p := dom R₀ ⟨R₀p,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    have e : d/2 < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b/8)) : ‖coords (d/2,0) (R₀^2) (R₀^2*U.Llo) 0‖ < b/8)
    linarith only [e,bp]
  have params (r : ℝ) (hr : r ∈ Ioc 0 R₀) (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2 := by
    have p := dom r hr L hl _ probe
    have e : r^2 < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using
        ((p 2).trans_le (min_le_right (Ω 2) (b/8)))
    have f : |r^2*L| < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs] using
        ((p 3).trans_le (min_le_right (Ω 3) (b/8)))
    exact ⟨by linarith only [e,bp],by linarith only [f,bp]⟩
  obtain ⟨R,hr,h₀,hh,tests⟩ := capture_rectangle (U := U) (R₀ := R₀) (H₀ := hf)
    (B := Bt) (K := Kb) (D := Db) (Kf := Kf) (Bll := Bll) (V := V) (CW := CW)
    valid R₀p hfp Bt1 box.bound_one (zero_le_one.trans Db1) (zero_le_one.trans Kf1) Bllp.le cp margin
  have rad {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 R₀ := ⟨h.1,h.2.trans hr.2⟩
  refine ⟨R,hr.1,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,box.bound_one,Db,Db1,U,φ,d,dp,θ₀,
    valid,region,crit,margin,(fun J hj r hr => win J hj r (rad hr)),
    (fun r hr L hl p hp i => (dom r (rad hr) L hl p hp i).trans_le (min_le_left ..)),
    coef,(fun t ht => fixed_core_radius valid hr.1 ap (zero_le_one.trans K1) ht),?_⟩
  intro J hj r hr
  obtain ⟨Y,lamf,pair,numeric⟩ := selected J hj r (rad hr)
  refine ⟨Y,lamf,pair,?_⟩
  intro θ h ht
  have ht' : h ∈ Ioc 0 hf := ⟨ht.1,ht.2.trans (hh.2.trans (min_le_left ..))⟩
  obtain ⟨S,e,aₛ,N,y,actual⟩ := numeric θ h ht'
  let T := F.atParam θ
  let M := gluedSelection T J (φ J) U d r h S aₛ N
  have ⟨r1,small,normal,cap,err,der⟩ := tests r hr h ht
  obtain ⟨row,inv,wt⟩ := tables θ
  obtain ⟨reg,db,lip⟩ := rates J hj
  have compared (w : Wing) (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      ActualPrefixComparison T J U w d r h L Bt Kb Db Kf M (Y w) := by
    have par := params r (rad hr) L hl
    exact actual_prefix_comparison box hΩ hn hj valid (crit J hj) region dp da hr.1 r1 hl par.1 par.2
      (zero_le_one.trans Bt1) (zero_le_one.trans Db1) (zero_le_one.trans Kf1)
      small normal cap row inv (F.order θ.1 θ.2) wt reg db lip
      (pair.transverse.actual.selected.wings w) (pair.transverse.actual.estimates w)
      (fun l hl u hu => by
        obtain ⟨k,z,c,_⟩ := (actual w).2 l hl u hu
        exact ⟨k,z,c⟩)
  obtain ⟨lamm,root⟩ := capture_actual_numeric_root pair (fun w => (actual w).1) valid hr.1 cp CWp Bllp.le
    (coef J hj) margin (win J hj r (rad hr)) compared err der
  exact ⟨S,e,aₛ,N,y,lamm,actual,compared,root⟩

end
end RKPilot.SmallStep.CompactFold.NumericRoot
