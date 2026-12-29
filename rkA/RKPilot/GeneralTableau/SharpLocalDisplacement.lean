module
public import RKPilot.GeneralTableau.SharpLocalMomentReadback

/-! The actual signed local bound and resulting sharp displacement
on the original selected flow and RK glued wings. All power budgets
and the independent radius and step upper faces are chosen before the
data and the actual flow pair; the latter is chosen before the
numerical tableau and step. The terminal shield remains separate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

set_option maxHeartbeats 2600000 in
theorem uniform_actual_sharp_local_displacement {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ h_f > (0:ℝ), ∃ h₀ ∈ Ioc 0 (min h_f 1),
      ∃ B > (0:ℝ), ∃ Bll > (0:ℝ), ∃ Bm > (0:ℝ), ∃ Bv > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ Bt ≥ (1:ℝ), ∃ Kb ≥ (1:ℝ), ∃ Db ≥ (1:ℝ),
      ∃ Bs ≥ (1:ℝ), ∃ Ks ≥ (1:ℝ), ∃ Ds ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param, ∃ b > (0:ℝ),
      ∃ Asigned ≥ (0:ℝ), ∃ psigned : ℕ, ∃ P_root > (0:ℝ), ∃ Q_root > (0:ℝ),
        FieldBox Ω ρ G b Ks (1/128) ∧ d ≤ b/2 ∧
        (∀ θ : F.Param, A06.RowBound (F.atParam θ).1 Bs ∧ A06.RowBound (inverseTable (F.atParam θ)).1 Bs ∧
          ∑ i, |(F.atParam θ).2.1 i| ≤ Bs) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2) ∧ U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
        V < 2*c*CW ∧
        (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
        (∀ J ∈ G, 2*c ≤ slopeCoefficient J) ∧
        ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ (Y : Wing → Plane → ℝ) (lamf : ℝ),
          RootedMatchingPair (F.atParam θ₀) J (φ J) U d r h_f C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 h₀,
            ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (aₛ : Wing → ℝ → ℝ)
              (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ) (lamm : ℝ),
              let T := F.atParam θ
              let M := gluedSelection T J (φ J) U d r h S aₛ N
              StepSmall Bs Ks h ∧
              (∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
                ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                  ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                    ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j) ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ActualPrefixComparison T J U w d r h L Bt Kb Db Kf M (Y w)) ∧
              ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
                ActualMomentPrefix T J U w d r h L Bs Ks Ds Kf K C a M (Y w) ∧
                  ActualMomentAnalyticReadback J (φ J) U w b d r h L Ks Ds M (Y w)) ∧
              (∀ L, |L-center J| ≤ CW*r → ∀ w,
                localSignedBound J T U w d r h L M (Y w) Asigned psigned) ∧
              |lamm-lamf-coefficient J T*h^2*r^4| ≤
                P_root*h^2*r^5+Q_root*r*Real.exp (-shieldDecay U/r^2) := by
  obtain ⟨R,Rp,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,b,bp,box,da,tables,params,valid,region,crit,margin,win,dom,coef,selected⟩ :=
    uniform_actual_numeric_root_moments_with_room hΩ hn F A₀ ℓ₀
  obtain ⟨avalue,avaluep,Mval,Mval1,data⟩ := uniform_value_data_bounds hΩ hn
  obtain ⟨av,avp,Mv,Mv1,vertical⟩ := uniform_vertical_first_data hΩ hn
  obtain ⟨af,afp,Mf,Mf1,field⟩ := uniform_scaled_fold_remainder_jet hΩ hn
  obtain ⟨A,A0,p,majorant⟩ := value_global_power_majorant U d K C Mval (min a avalue)
  obtain ⟨D,Dp,poly⟩ := uniform_projection_coefficients hn F
  obtain ⟨dD,dDp,positiveD⟩ := hn.2.2.1
  let budget := originalSignedLocalBudget U d Bs Ks Ds Kf K C a Mval A CW av Mv af Mf D p
  obtain ⟨Asigned,Asigned0,psigned,bound⟩ := PolynomialBudget.majorant (SignedLocalBudget.polynomial budget)
  let Dm := actualMomentBudget U Bs Ks Ds Kf K C a
  let amp := comparisonAmplitude U Kf Ks
  let Mo := momentBudget comparisonExponent psigned
  let Pr := (1+2*D*|Dm|+3*E*D)/c
  let Q := 1+|sectionShield U Kf Ks|+amp*D
  let Qr := 2*Q/c
  let P_root := Pr+2*Asigned*amp*Mo/c
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have Mo0 : 0 ≤ Mo := (momentBudget_pos (by norm_num [comparisonExponent] : 0<comparisonExponent) psigned).le
  have Prp : 0 < Pr := by unfold Pr; positivity
  have Qrp : 0 < Qr := by unfold Qr Q; positivity
  have Prp' : 0 < P_root := by unfold P_root; positivity
  refine ⟨R,Rp,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,b,bp,Asigned,Asigned0,psigned,P_root,Prp',Qr,Qrp,
    box,da,tables,params,valid,region,crit,margin,win,dom,coef,?_⟩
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
  have hD : J.1 3+2≠0 := (dDp.trans_le (positiveD J hj)).ne'
  obtain ⟨Ab,qb,kb⟩ := poly J hj θ
  obtain ⟨row,inv,wt⟩ := tables θ
  have ord := F.order θ.1 θ.2
  have locEst (L : ℝ) (window : |L-center J|≤CW*r) (w : Wing) :
      localSignedBound J T U w d r h L M (Y w) Asigned psigned := by
    have hl := Ioo_subset_Icc_self (win J hj r hr L window)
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
      (zero_le_one.trans Mv1) A0 CWp.le (zero_le_one.trans Mf1) Dp.le Bs1 (zero_le_one.trans Ds1)
      (zero_le_one.trans Kf1) majorant domain hl hc window small da par.1 par.2 region ord row inv wt
      (fun P P1 LP cut => field J hj w r L P rp P1 LP cut) qb Ab read.1 read.2 unique bound
  refine ⟨S,e,aₛ,N,y,lamm,small,actual,compared,root,moments,locEst,?_⟩
  have hl : lamm/r^2∈Icc U.Llo U.Lhi :=
    ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by simpa only [mul_comm] using root.interior.1.le),
      (div_le_iff₀ (sq_pos_of_pos rp)).mpr (by simpa only [mul_comm] using root.interior.2.le)⟩
  have window : |lamm/r^2-center J|≤CW*r := by
    rw [show lamm/r^2-center J=(lamm-r^2*center J)/r^2 by field_simp [rp.ne'],
      abs_div,abs_of_nonneg (sq_nonneg r)]
    exact (div_le_iff₀ (sq_pos_of_pos rp)).mpr (root.centerLocation.trans_eq (by ring))
  have r1 := (moments .repelling (lamm/r^2) hl).2.radius_one
  obtain ⟨bplus,eplus,plus⟩ := actual_signed_wing_projection rp r1 hp h1 valid region ord
    (moments .repelling (lamm/r^2) hl).1
  obtain ⟨bminus,eminus,minus⟩ := actual_signed_wing_projection rp r1 hp h1 valid region ord
    (moments .attracting (lamm/r^2) hl).1
  have proj : projectionBudget J T Dm≤D*|Dm| := by
    let A := |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|
    change A*Dm≤D*|Dm|
    have A0 : 0≤A := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (le_abs_self Dm) A0).trans
      (mul_le_mul_of_nonneg_right Ab (abs_nonneg _))
  have P' : (2*projectionBudget J T Dm+3*E*|coefficient J T|)/c≤Pr := by
    unfold Pr
    apply div_le_div_of_nonneg_right _ cp.le
    nlinarith only [proj,mul_le_mul_of_nonneg_left kb Ep.le]
  have Qbound : shiftedShield T U Kf Ks≤Q := by
    unfold shiftedShield Q
    change sectionShield U Kf Ks+amp*|heightShift T|≤_
    linarith only [le_abs_self (sectionShield U Kf Ks),mul_le_mul_of_nonneg_left qb amp0]
  have e : |lamm-lamf-coefficient J T*h^2*r^4|≤
      Pr*h^2*r^5+(r/c)*|bplus-bminus|+Qr*r*Real.exp (-shieldDecay U/r^2) :=
    (actual_displacement_reduction pair root valid rp cp hD plus minus).trans (by
      have b := mul_le_mul_of_nonneg_right P' (by positivity : 0≤h^2*r^5)
      have q := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left Qbound (by norm_num : (0:ℝ)≤2)) cp.le)
        (by positivity : 0≤r*Real.exp (-shieldDecay U/r^2))
      change ((2*projectionBudget J T Dm+3*E*|coefficient J T|)/c)*h^2*r^5+
        (r/c)*|bplus-bminus|+(2*shiftedShield T U Kf Ks/c)*r*Real.exp (-shieldDecay U/r^2)≤
        Pr*h^2*r^5+(r/c)*|bplus-bminus|+Qr*r*Real.exp (-shieldDecay U/r^2)
      refine add_le_add (add_le_add ?_ (le_refl _)) ?_
      · simpa only [mul_assoc] using b
      · simpa only [Qr,mul_assoc] using q)
  have bp := actual_signed_bulk_from_local plus Asigned0 (locEst (lamm/r^2) window .repelling)
  have bm := actual_signed_bulk_from_local minus Asigned0 (locEst (lamm/r^2) window .attracting)
  have bd := (abs_sub bplus bminus).trans (add_le_add bp bm)
  have q := mul_le_mul_of_nonneg_left bd (by positivity : 0≤r/c)
  have id : (r/c)*(Asigned*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent psigned*r^2*(h*r)^2+
      Asigned*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent psigned*r^2*(h*r)^2) =
      (2*Asigned*amp*Mo/c)*h^2*r^5 := by unfold amp Mo; ring
  rw [id] at q
  exact e.trans (by unfold P_root; linarith only [q])

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
