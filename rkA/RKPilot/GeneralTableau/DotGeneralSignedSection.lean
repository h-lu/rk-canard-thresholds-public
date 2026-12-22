module
public import RKPilot.GeneralTableau.SharpLocalMomentReadback

/-! Signed transport on the original equations at every common detuning in
a prescribed window. The stopped product at the exit remains explicit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

/-- The same two stopping products occur in the wing estimates and in the
physical section difference. The latter uses repelling minus attracting. -/
structure StoppedSection {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (U : Uniform) (d r h L Bs Ks Ds Kf K C a P Q : ℝ) (M : Selection)
    (Y : Wing → Plane → ℝ) (bulk term : Wing → ℝ) : Prop where
  transport : ∀ w, ActualSignedWing J T U w d r h L Bs Ks Ds Kf K C a M (Y w) (bulk w) (term w)
  terminal : ∀ w, |term w| ≤ Q*Real.exp (-shieldDecay U/r^2)
  wing : ∀ w,
    |(FlowLimit.innerHeight M U w r (0,L)-Y w (0,L))/r^2-heightShift T*(h*r)^2+
      outward w*(sectionResponseCoefficient J T/2)*r*(h*r)^2-term w| ≤ P*r^2*(h*r)^2
  sectionDiff :
    |detuningSplit M r L-detuningSplit (innerFlowReading r Y) r L+
      sectionResponseCoefficient J T*r^3*(h*r)^2-r^2*(term .repelling-term .attracting)| ≤
        2*P*h^2*r^6

set_option maxHeartbeats 1200000 in
private theorem close_stopped_section {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {d r h L Bs Ks Ds Kf K C a Q A D : ℝ} {p : ℕ}
    {M : Selection} {Y : Wing → Plane → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (valid : U.valid)
    (region : U.stageRegion = ball 0 d) (ord : orderTwo T)
    (pref : ∀ w, ActualMomentPrefix T J U w d r h L Bs Ks Ds Kf K C a M (Y w))
    (A0 : 0 ≤ A) (loc : ∀ w, localSignedBound J T U w d r h L M (Y w) A p)
    (proj : projectionBudget J T (actualMomentBudget U Bs Ks Ds Kf K C a) ≤ D)
    (shield : shiftedShield T U Kf Ks ≤ Q) :
    ∃ bulk term, StoppedSection J T U d r h L Bs Ks Ds Kf K C a
      (1+D+A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p) Q M Y bulk term := by
  choose bulk term read using fun w => actual_signed_wing_projection rp r1 hp h1 valid region ord (pref w)
  let B := A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p
  let P := 1+D+B
  have wing (w : Wing) :
      |(FlowLimit.innerHeight M U w r (0,L)-Y w (0,L))/r^2-heightShift T*(h*r)^2+
        outward w*(sectionResponseCoefficient J T/2)*r*(h*r)^2-term w| ≤ P*r^2*(h*r)^2 := by
    have e := (read w).projection.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right proj (sq_nonneg _)) (sq_nonneg _))
    have b : |bulk w| ≤ B*r^2*(h*r)^2 := actual_signed_bulk_from_local (read w) A0 (loc w)
    rw [show ∀ x : ℝ, x-term w = x-(term w+bulk w)+bulk w from fun x => by ring]
    exact ((abs_add_le ..).trans (add_le_add e b)).trans (by
      unfold P
      linarith only [show 0 ≤ r^2*(h*r)^2 by positivity])
  refine ⟨bulk,term,read,fun w => (read w).shielding.trans
    (mul_le_mul_of_nonneg_right shield (Real.exp_pos _).le),wing,?_⟩
  let Δ := detuningSplit M r L-detuningSplit (innerFlowReading r Y) r L
  let S := sectionResponseCoefficient J T
  let d₀ := fun w => (FlowLimit.innerHeight M U w r (0,L)-Y w (0,L))/r^2-heightShift T*(h*r)^2
  have diff : Δ = r^2*(d₀ .repelling-d₀ .attracting) := by
    unfold Δ d₀
    rw [numeric_detuning_read rp M valid,flow_detuning_read rp Y]
    field_simp [rp.ne']
    ring
  let err := fun w => d₀ w+outward w*(S/2)*r*(h*r)^2-term w
  change |Δ+S*r^3*(h*r)^2-r^2*(term .repelling-term .attracting)| ≤ 2*P*h^2*r^6
  rw [show Δ+S*r^3*(h*r)^2-r^2*(term .repelling-term .attracting) =
          r^2*(err .repelling-err .attracting) by rw [diff]; unfold err outward; ring,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (wing .repelling) (wing .attracting))) (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 2600000 in
/-- `W` may be chosen from a different admission construction before the two
upper faces are selected. The only restriction on the detuning is membership
in the reference interval and in that prescribed window. -/
theorem uniform_actual_signed_sections {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (W : ℝ) (Wp : 0 < W) :
    ∃ R > (0:ℝ), ∃ h_f > (0:ℝ), ∃ h₀ ∈ Ioc 0 (min h_f 1),
      ∃ B > (0:ℝ), ∃ Bll > (0:ℝ), ∃ Bm > (0:ℝ), ∃ Bv > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 0, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ Bs ≥ (1:ℝ), ∃ Ks ≥ (1:ℝ), ∃ Ds ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
      ∃ P > (0:ℝ), ∃ Q > (0:ℝ),
        U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
        (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
        ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ (Y : Wing → Plane → ℝ) (lamf : ℝ),
          RootedMatchingPair (F.atParam θ₀) J (φ J) U d r h_f C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 h₀, ∃ M : Selection,
            (∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ k z, PaperStoppedChain (F.atParam θ) J U w d r h L 0 M k z) ∧
            ∀ L ∈ Icc U.Llo U.Lhi, |L-center J| ≤ W*r →
              ∃ bulk term, StoppedSection J (F.atParam θ) U d r h L Bs Ks Ds Kf K C a P Q M Y bulk term := by
  obtain ⟨R,Rp,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,b,bp,box,da,tables,params,valid,region,crit,margin,win,dom,coef,selected⟩ :=
    uniform_actual_numeric_root_moments_with_room hΩ hn F 0 0
  obtain ⟨avalue,avaluep,Mval,Mval1,data⟩ := uniform_value_data_bounds hΩ hn
  obtain ⟨av,avp,Mv,Mv1,vertical⟩ := uniform_vertical_first_data hΩ hn
  obtain ⟨af,afp,Mf,Mf1,field⟩ := uniform_scaled_fold_remainder_jet hΩ hn
  obtain ⟨A,A0,p,majorant⟩ := value_global_power_majorant U d K C Mval (min a avalue)
  obtain ⟨D,Dp,poly⟩ := uniform_projection_coefficients hn F
  let budget := originalSignedLocalBudget U d Bs Ks Ds Kf K C a Mval A W av Mv af Mf D p
  obtain ⟨Asigned,Asigned0,psigned,bound⟩ := PolynomialBudget.majorant (SignedLocalBudget.polynomial budget)
  let Dm := actualMomentBudget U Bs Ks Ds Kf K C a
  let amp := comparisonAmplitude U Kf Ks
  let Mo := momentBudget comparisonExponent psigned
  let P := 1+D*|Dm|+Asigned*amp*Mo
  let Q := 1+|sectionShield U Kf Ks|+amp*D
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have Mo0 : 0 ≤ Mo := (momentBudget_pos (by norm_num [comparisonExponent] : 0<comparisonExponent) psigned).le
  have Pp : 0 < P := by unfold P; positivity
  have Qp : 0 < Q := by unfold Q; positivity
  refine ⟨R,Rp,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,P,Pp,Q,Qp,valid,region,crit,win,dom,?_⟩
  intro J hj r hr
  obtain ⟨Y,lamf,pair,numeric⟩ := selected J hj r hr
  have rp := hr.1
  have domain (w : Wing) (x : Plane) (hx : x∈innerDomain U r) :
      coords (innerPoint w r (Y w) x) (r^2) (r^2*x.2)∈disc ρ := by
    have room : innerPoint w r (Y w) x∈U.stageRegion := by
      rw [region,mem_ball_zero_iff]
      exact ((pair.transverse.actual.selected.wings w).room x hx).trans_lt (half_lt_self dp)
    intro i
    exact (dom r hr x.2 hx.2 _ room i).trans (hΩ i).2
  have hc : center J∈Icc U.Llo U.Lhi :=
    Ioo_subset_Icc_self (win J hj r hr _ (by rw [sub_self,abs_zero]; positivity))
  refine ⟨Y,lamf,pair,?_⟩
  intro θ h ht
  obtain ⟨S,e,aₛ,N,y,lamm,small,actual,compared,root,moments⟩ := numeric θ h ht
  let T := F.atParam θ
  let M := gluedSelection T J (φ J) U d r h S aₛ N
  have hp := ht.1
  have h1 : h≤1 := ht.2.trans (hh.2.trans (min_le_right ..))
  obtain ⟨Ab,qb,kb⟩ := poly J hj θ
  obtain ⟨row,inv,wt⟩ := tables θ
  have ord := F.order θ.1 θ.2
  have locEst (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) (window : |L-center J|≤W*r) (w : Wing) :
      localSignedBound J T U w d r h L M (Y w) Asigned psigned := by
    have par := params r hr L hl
    have read := moments w L hl
    have unique : ∀ k z k' z', PaperStoppedChain T J U w d r h L 0 M k z →
        PaperStoppedChain T J U w d r h L 0 M k' z' → k=k' ∧ ∀ j≤k,z j=z' j := by
      obtain ⟨k₀,z₀,_,same⟩ := (actual w).2 L hl 0 ⟨le_rfl,(half_pos valid.1).le⟩
      intro k z k' z' ch ch'
      obtain ⟨eq,t⟩ := same k z ch
      obtain ⟨eq',t'⟩ := same k' z' ch'
      subst k
      subst k'
      exact ⟨rfl,fun j hj => (t j hj).symm.trans (t' j hj)⟩
    exact actual_local_signed_bound box hΩ hn hj valid pair.transverse (data J hj) (vertical J hj)
      ap avaluep avp afp rp dp.le (zero_le_one.trans K1) Cp.le (zero_le_one.trans Mval1)
      (zero_le_one.trans Mv1) A0 Wp.le (zero_le_one.trans Mf1) Dp.le Bs1 (zero_le_one.trans Ds1)
      (zero_le_one.trans Kf1) majorant domain hl hc window small da par.1 par.2 region ord row inv wt
      (fun P P1 LP cut => field J hj w r L P rp P1 LP cut) qb Ab read.1 read.2 unique bound
  have proj : projectionBudget J T Dm≤D*|Dm| := by
    let A := |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|
    change A*Dm≤D*|Dm|
    have A0 : 0≤A := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (le_abs_self Dm) A0).trans
      (mul_le_mul_of_nonneg_right Ab (abs_nonneg _))
  have Qbound : shiftedShield T U Kf Ks≤Q := by
    unfold shiftedShield Q
    change sectionShield U Kf Ks+amp*|heightShift T|≤_
    linarith only [le_abs_self (sectionShield U Kf Ks),mul_le_mul_of_nonneg_left qb amp0]
  refine ⟨M,?_,?_⟩
  · intro w L hl
    obtain ⟨k,z,ch,_⟩ := (actual w).2 L hl 0 ⟨le_rfl,(half_pos valid.1).le⟩
    exact ⟨k,z,ch⟩
  intro L hl winL
  exact close_stopped_section rp (moments .repelling L hl).2.radius_one hp h1 valid region ord
    (fun w => (moments w L hl).1) Asigned0 (locEst L hl winL) proj Qbound

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
