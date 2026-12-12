module
public import RKPilot.GeneralTableau.SharpProjectionBounds

/-! Uniform original-class signed displacement reduction. This is not
an existence theorem for a different root. It strengthens the
comparison of the same selected pair, and leaves one local analytic
estimate as the stated missing hypothesis for the sharp law. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

structure SignedSectionReading {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (d r h L B Kb Db Kf K C a lamf P Q : ℝ) (Y : Wing → Plane → ℝ) (M : Selection)
    (bplus bminus eplus eminus : ℝ) : Prop where
  repelling : ActualSignedWing J T U .repelling d r h L B Kb Db Kf K C a M (Y .repelling) bplus eplus
  attracting : ActualSignedWing J T U .attracting d r h L B Kb Db Kf K C a M (Y .attracting) bminus eminus
  corrected :
    |correctedSplit J T Y M r h lamf L-r^2*((bplus-bminus)+(eplus-eminus))| ≤ P*r^4*(h*r)^2
  shieldPlus : |eplus| ≤ Q*Real.exp (-shieldDecay U/r^2)
  shieldMinus : |eminus| ≤ Q*Real.exp (-shieldDecay U/r^2)

set_option maxHeartbeats 2400000 in
/-- All constants precede J,r,θ,h, and the actual flow witness is
chosen before θ,h. The signed coefficient and O(h²r⁵) projection
error have been isolated, but the transported local remainder
bplus-bminus is retained in the unconditional law. The final
implication gives the exact missing local estimate sufficient to
close the original sharp absolute displacement for these witnesses. -/
theorem uniform_actual_sharp_displacement_bridge {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ h_f > (0:ℝ), ∃ h₀ ∈ Ioc 0 (min h_f 1),
      ∃ B > (0:ℝ), ∃ Bll > (0:ℝ), ∃ Bm > (0:ℝ), ∃ Bv > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ Bt ≥ (1:ℝ), ∃ Kb ≥ (1:ℝ), ∃ Db ≥ (1:ℝ),
      ∃ Bs ≥ (1:ℝ), ∃ Ks ≥ (1:ℝ), ∃ Ds ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param, ∃ b > (0:ℝ),
      ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∃ P_root > (0:ℝ), ∃ Q_root > (0:ℝ),
        FieldBox Ω ρ G b Ks (1/128) ∧ U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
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
              (∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
                ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                  ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                    ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j) ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
                ActualMomentPrefix T J U w d r h L Bs Ks Ds Kf K C a M (Y w) ∧
                  ActualMomentAnalyticReadback J (φ J) U w b d r h L Ks Ds M (Y w)) ∧
              ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm ∧
              (∀ L ∈ Icc U.Llo U.Lhi, ∃ bplus bminus eplus eminus,
                SignedSectionReading J T U d r h L Bs Ks Ds Kf K C a lamf P Q Y M bplus bminus eplus eminus) ∧
              (∃ bplus bminus eplus eminus,
                SignedSectionReading J T U d r h (lamm/r^2) Bs Ks Ds Kf K C a lamf P Q Y M bplus bminus eplus eminus ∧
                |lamm-lamf-coefficient J T*h^2*r^4| ≤ P_root*h^2*r^5+
                  (r/c)*|bplus-bminus|+Q_root*r*Real.exp (-shieldDecay U/r^2) ∧
                ∀ A ≥ (0:ℝ), ∀ p : ℕ,
                  (∀ w, localSignedBound J T U w d r h (lamm/r^2) M (Y w) A p) →
                  |lamm-lamf-coefficient J T*h^2*r^4| ≤
                    (P_root+2*A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p/c)*h^2*r^5+
                      Q_root*r*Real.exp (-shieldDecay U/r^2)) := by
  obtain ⟨R₀,R₀p,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,b,bp,box,valid,region,crit,margin,win,dom,coef,selected⟩ :=
    uniform_actual_numeric_root_moments hΩ hn F A₀ ℓ₀
  obtain ⟨D,Dp,poly⟩ := uniform_projection_coefficients hn F
  obtain ⟨dD,dDp,positiveD⟩ := hn.2.2.1
  let R := min R₀ 1
  let Dm := actualMomentBudget U Bs Ks Ds Kf K C a
  let P := 1+2*D*|Dm|+E*D
  let amp := comparisonAmplitude U Kf Ks
  let Q := 1+|sectionShield U Kf Ks|+amp*D
  let Pr := (P+2*E*D)/c
  let Qr := 2*Q/c
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have Pp : 0 < P := by unfold P; positivity
  have Qp : 0 < Q := by unfold Q; positivity
  have rad {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 R₀ := ⟨h.1,h.2.trans (min_le_left ..)⟩
  refine ⟨R,lt_min R₀p zero_lt_one,hf,hfp,h₀,hh,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,Ks1,Ds,Ds1,U,φ,d,dp,θ₀,b,bp,
    P,Pp,Q,Qp,Pr,by unfold Pr; positivity,Qr,by unfold Qr; positivity,
    box,valid,region,crit,margin,(fun J hj r hr => win J hj r (rad hr)),
    (fun r hr L hl p hp => dom r (rad hr) L hl p hp),coef,?_⟩
  intro J hj r hr
  obtain ⟨Y,lamf,pair,numeric⟩ := selected J hj r (rad hr)
  refine ⟨Y,lamf,pair,?_⟩
  intro θ h ht
  obtain ⟨S,e,aₛ,N,y,lamm,actual,_,root,moments⟩ := numeric θ h ht
  let T := F.atParam θ
  let M := gluedSelection T J (φ J) U d r h S aₛ N
  let A := |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|
  have rp := hr.1
  have hp := ht.1
  have r1 : r ≤ 1 := hr.2.trans (min_le_right ..)
  have h1 : h ≤ 1 := ht.2.trans (hh.2.trans (min_le_right ..))
  have hD : J.1 3+2 ≠ 0 := (dDp.trans_le (positiveD J hj)).ne'
  obtain ⟨Ab,qb,kb⟩ := poly J hj θ
  change A ≤ D at Ab
  change |heightShift T| ≤ D at qb
  change |coefficient J T| ≤ D at kb
  have proj : projectionBudget J T Dm ≤ D*|Dm| := by
    change A*Dm ≤ D*|Dm|
    have A0 : 0 ≤ A := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (le_abs_self Dm) A0).trans
      (mul_le_mul_of_nonneg_right Ab (abs_nonneg _))
  have Pbound : sectionProjectionBudget J T U Bs Ks Ds Kf K C a E ≤ P := by
    unfold sectionProjectionBudget
    change 2*projectionBudget J T Dm+E*|coefficient J T| ≤ _
    unfold P
    nlinarith only [proj,mul_le_mul_of_nonneg_left kb Ep.le]
  have Qbound : shiftedShield T U Kf Ks ≤ Q := by
    unfold shiftedShield Q
    change sectionShield U Kf Ks+amp*|heightShift T| ≤ _
    linarith only [le_abs_self (sectionShield U Kf Ks),mul_le_mul_of_nonneg_left qb amp0]
  have signed (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      ∃ bplus bminus eplus eminus,
        SignedSectionReading J T U d r h L Bs Ks Ds Kf K C a lamf P Q Y M bplus bminus eplus eminus := by
    obtain ⟨bplus,eplus,plus⟩ := actual_signed_wing_projection hr.1 r1 ht.1 h1 valid region
      (F.order θ.1 θ.2) (moments .repelling L hl).1
    obtain ⟨bminus,eminus,minus⟩ := actual_signed_wing_projection hr.1 r1 ht.1 h1 valid region
      (F.order θ.1 θ.2) (moments .attracting L hl).1
    exact ⟨bplus,bminus,eplus,eminus,⟨plus,minus,
      (actual_corrected_section_reduction pair valid hr.1 hD plus minus).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Pbound (by positivity)) (sq_nonneg _)),
      plus.shielding.trans (mul_le_mul_of_nonneg_right Qbound (Real.exp_pos _).le),
      minus.shielding.trans (mul_le_mul_of_nonneg_right Qbound (Real.exp_pos _).le)⟩⟩
  refine ⟨S,e,aₛ,N,y,lamm,actual,moments,root,signed,?_⟩
  have hl : lamm/r^2 ∈ Icc U.Llo U.Lhi :=
    ⟨(le_div_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using root.interior.1.le),
      (div_le_iff₀ (sq_pos_of_pos hr.1)).mpr (by simpa only [mul_comm] using root.interior.2.le)⟩
  obtain ⟨bplus,bminus,eplus,eminus,read⟩ := signed (lamm/r^2) hl
  have P' : (2*projectionBudget J T Dm+3*E*|coefficient J T|)/c ≤ Pr := by
    unfold Pr
    apply div_le_div_of_nonneg_right _ cp.le
    unfold P
    nlinarith only [proj,mul_le_mul_of_nonneg_left kb Ep.le]
  have e : |lamm-lamf-coefficient J T*h^2*r^4| ≤
      Pr*h^2*r^5+(r/c)*|bplus-bminus|+Qr*r*Real.exp (-shieldDecay U/r^2) :=
    (actual_displacement_reduction pair root valid hr.1 cp hD read.repelling read.attracting).trans (by
      have b := mul_le_mul_of_nonneg_right P' (by positivity : 0 ≤ h^2*r^5)
      have q := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left Qbound (by norm_num : (0:ℝ) ≤ 2)) cp.le) (by positivity : 0 ≤ r*Real.exp (-shieldDecay U/r^2))
      unfold Qr
      nlinarith only [b,q])
  refine ⟨bplus,bminus,eplus,eminus,read,e,?_⟩
  intro A A0 p locEst
  have plus := actual_signed_bulk_from_local read.repelling A0 (locEst .repelling)
  have minus := actual_signed_bulk_from_local read.attracting A0 (locEst .attracting)
  have b := (abs_sub bplus bminus).trans (add_le_add plus minus)
  have q := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ r/c)
  have id : (r/c)*(A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p*r^2*(h*r)^2+
      A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p*r^2*(h*r)^2) =
      (2*A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p/c)*h^2*r^5 := by ring
  rw [id] at q
  have bd : Pr*h^2*r^5+(r/c)*|bplus-bminus|+Qr*r*Real.exp (-shieldDecay U/r^2) ≤
      (Pr+2*A*comparisonAmplitude U Kf Ks*momentBudget comparisonExponent p/c)*h^2*r^5+
        Qr*r*Real.exp (-shieldDecay U/r^2) := by linarith only [q]
  exact e.trans bd

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
