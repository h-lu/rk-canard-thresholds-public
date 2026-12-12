module
public import RKPilot.GeneralTableau.SharpLocalCell

/-! Close localSignedBound on the original retained prefix using the
actual parent readbacks. The constants of the power majorant are
chosen from a polynomial involving only the uniform inputs. The
actual chain and the secants (also at zero gaps) are unique on this
prefix, so the universal quantifiers in localSignedBound are retained. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical FlowLimit CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
noncomputable section

def originalSignedLocalBudget (U : Uniform) (d Bt Kb Db Kf K C a M A CW av Mv af Mf Dproj : ℝ)
    (p : ℕ) : SignedLocalBudget :=
  let D := prefixStateProfileBudget U d M A CW Bt Kb Db Kf p
  { U := U, table := Bt, field := Kb, coeff := M, state := D,
    slope := 4*D+(A+2*CW*(1+2*M)), detuning := CW, analytic := Mf,
    normal := (1+8*Kb*pointSizeBudget U Kb)*(Db*localizedStateBudget U Bt Kb Db Kf+
      verticalJetBudget U K C Mv Kb (min a av))+Mv*(16*flowModelBudget U K C Kb a),
    projection := Dproj, mesh := meshJetBudget U Bt Kb Db Kf K C a,
    coarse := chordResidualBudget Bt (comparisonScale Bt Kb Db (pointSizeBudget U Kb)) Db,
    cutoff := af, exponent := max (max p 2) 6 }

theorem original_signed_local_budget_valid (U : Uniform) {d Bt Kb Db Kf K C a M A CW av Mv af Mf Dproj : ℝ}
    (valid : U.valid) (d0 : 0≤d) (Bt1 : 1≤Bt) (Kb0 : 0≤Kb) (Db0 : 0≤Db) (Kf0 : 0≤Kf)
    (K0 : 0≤K) (C0 : 0≤C) (ap : 0<a) (M0 : 0≤M) (A0 : 0≤A) (CW0 : 0≤CW)
    (Mv0 : 0≤Mv) (afp : 0<af) (Mf0 : 0≤Mf) (Dproj0 : 0≤Dproj) (p : ℕ) :
    (originalSignedLocalBudget U d Bt Kb Db Kf K C a M A CW av Mv af Mf Dproj p).Valid := by
  let D := prefixStateProfileBudget U d M A CW Bt Kb Db Kf p
  have Bt0 := zero_le_one.trans Bt1
  have det := detuningWidth_nonneg U
  have loc := localizedStateBudget_nonneg U Bt0 Kb0 Db0 Kf0
  have F0 := flowModelBudget_nonneg U K0 C0 Kb0 ap
  have pp : 0≤pointSizeBudget U Kb := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have s0 := zero_le_one.trans (comparisonScale_ge Bt0 Kb0 Db0 pp).1
  have cb := chordResidualBudget_nonneg Bt0 s0 Db0
  have trap : 0≤cellScaleBudget Bt Kb Db (pointSizeBudget U Kb) := by
    unfold cellScaleBudget physicalTravelBudget
    positivity
  have Cb := trapezoidBudget_nonneg Bt0 trap Db0
  have normal : 0≤verticalJetBudget U K C Mv Kb (min a av) := by unfold verticalJetBudget; positivity
  have D0 : 0≤D := by
    unfold D prefixStateProfileBudget
    have := valid.1
    have := (gaussianBudget_pos (by norm_num : 0<(2:ℝ)) (max p 2)).le
    positivity
  unfold SignedLocalBudget.Valid originalSignedLocalBudget
  dsimp only
  refine ⟨Bt1,Kb0,M0,D0,?_,CW0,Mf0,?_,Dproj0,?_,cb,afp⟩
  · change 0≤4*D+(A+2*CW*(1+2*M))
    positivity
  · positivity
  · unfold meshJetBudget
    positivity

/-- By uniqueness of the stopped history, a bound on the actual
retained prefix supplies the exact universal localSignedBound.
This also checks the zero-gap convention for the normal column. -/
theorem local_signed_bound_of_unique_prefix {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {w : Wing} {d r h L A : ℝ} {p₀ : ℕ} {M : Selection} {Y : Plane → ℝ}
    {k N : ℕ} {z : ℕ → ℝ} {v : ℝ → ℝ}
    (_chain : PaperStoppedChain T J U w d r h L 0 M k z) (Nk : N≤k)
    (stop : U.δ/(4*r)≤z N) (first : ∀ j<N,z j<U.δ/(4*r))
    (nodes : ∀ j≤N,z j∈innerInterval U r)
    (unique : ∀ k' z', PaperStoppedChain T J U w d r h L 0 M k' z' → k=k' ∧ ∀ j≤k,z j=z' j)
    (columns : let m := scaledReading r (innerHeight M U w r) L
      let f := scaledReading r Y L
      let p := spatialSlope J w r L f
      let F := scaledRates J w r L
      ∀ t∈innerInterval U r,
        (F (t,m t)).2-p t*(F (t,m t)).1=v t*(m t-f t) ∧ (m t=f t → v t=flowNormalColumn J w r L f t))
    (est : let m := scaledReading r (innerHeight M U w r) L
      let f := scaledReading r Y L
      let p := spatialSlope J w r L f
      let F := scaledRates J w r L
      ∀ j<N,|signedLocalRemainder J T w r (h*r) F m f p v (z j) (z (j+1))|≤A*(h*r)^3*r^2*(1+z (j+1))^p₀) :
    localSignedBound J T U w d r h L M Y A p₀ := by
  unfold localSignedBound
  intro k' z' N' v' c Nk' _ stop' first' nodes'
  dsimp only
  intro columns'
  obtain ⟨eq,same⟩ := unique k' z' c
  subst k'
  have NN := first_prefix_length_unique Nk Nk' same ⟨stop,stop'⟩ first first'
  subst N'
  intro j hj
  have eqv (x : ℝ) (hx : x∈innerInterval U r) : v x=v' x :=
    normal_column_unique (columns x hx).1 (columns' x hx).1 (columns x hx).2 (columns' x hx).2
  have t' := same j (hj.le.trans Nk)
  have s' := same (j+1) ((by omega : j+1≤N).trans Nk)
  rw [← t',← s']
  have vt := eqv (z j) (nodes j hj.le)
  have vs := eqv (z (j+1)) (nodes (j+1) (by omega))
  -- The residual reads the secant only at these two actual nodes.
  have e := est j hj
  unfold signedLocalRemainder realCellDefect at e ⊢
  rwa [← vt,← vs]

set_option maxHeartbeats 2600000 in
/-- The actual local signed bound for the selected original wings
on the response window. All analytic and geometric premises are
the named earlier original-class readbacks. The only radius-step
restriction is the ordinary independent upper-face StepSmall.
The uniform power majorant is supplied by
SignedLocalBudget.polynomial.majorant, before any J,r,h are read. -/
theorem actual_local_signed_bound {ρ Ω : Radii} {G : Set (Data ρ)}
    {n n₀ : ℕ} {J : Data ρ} {T : Table n} {T₀ : Table n₀}
    {U : Uniform} {φ : ℝ → ℝ} {w : Wing}
    {d r h Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c a' M₀ A CW L b Kb Db Bt av Mv af Mf Dproj A₀ : ℝ}
    {p p₀ : ℕ} {Y : Wing → Plane → ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (hj : J∈G) (valid : U.valid)
    (pair : TransverseMatchingPair T₀ J φ U d r Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : ValueDataBounds J a' M₀) (vertical : VerticalFirstData J av Mv)
    (ap : 0<a) (ap' : 0<a') (avp : 0<av) (afp : 0<af)
    (rp : 0<r) (dp : 0≤d) (K0 : 0≤K) (C0 : 0≤C) (M00 : 0≤M₀) (Mv0 : 0≤Mv)
    (A0 : 0≤A) (CW0 : 0≤CW) (Mf0 : 0≤Mf) (Dproj0 : 0≤Dproj)
    (Bt1 : 1≤Bt) (Db0 : 0≤Db) (Kf0 : 0≤Kf)
    (majorant : ∀ z≥0, valueGlobalBudget U d K C M₀ (min a a') (1+z)≤A*(1+z)^p)
    (domain : ∀ w, ∀ v∈innerDomain U r, coords (innerPoint w r (Y w) v) (r^2) (r^2*v.2)∈disc ρ)
    (hl : L∈Icc U.Llo U.Lhi) (hc : center J∈Icc U.Llo U.Lhi) (window : |L-center J|≤CW*r)
    (small : StepSmall Bt Kb h) (da : d≤b/2) (ep : r^2≤b/2) (lp : |r^2*L|≤b/2)
    (region : U.stageRegion=ball 0 d) (ord : orderTwo T)
    (row : A06.RowBound T.1 Bt) (inv : A06.RowBound (inverseTable T).1 Bt)
    (wt : ∑ i, |T.2.1 i|≤Bt)
    (field : ∀ P, 1≤P → |L|≤P^2 → r*(P+2)<af →
      LocalRemainderJet (scaledFoldRemainder J w r L) P (Mf*r^2*(P+2)^4))
    (qB : |heightShift T|≤Dproj)
    (poly : |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|≤Dproj)
    (pref : ActualMomentPrefix T J U w d r h L Bt Kb Db Kf K C a M (Y w))
    (read : ActualMomentAnalyticReadback J φ U w b d r h L Kb Db M (Y w))
    (unique : ∀ k z k' z', PaperStoppedChain T J U w d r h L 0 M k z →
      PaperStoppedChain T J U w d r h L 0 M k' z' → k=k' ∧ ∀ j≤k,z j=z' j)
    (budget : ∀ s≥0, (originalSignedLocalBudget U d Bt Kb Db Kf K C a M₀ A CW av Mv af Mf Dproj p).error s≤A₀*(1+s)^p₀) :
    localSignedBound J T U w d r h L M (Y w) A₀ p₀ := by
  let b₀ := originalSignedLocalBudget U d Bt Kb Db Kf K C a M₀ A CW av Mv af Mf Dproj p
  let q := max (max p 2) 6
  let H := h*r
  let m := scaledReading r (innerHeight M U w r) L
  let f := scaledReading r (Y w) L
  let slope := spatialSlope J w r L f
  let F := scaledRates J w r L
  let D := prefixStateProfileBudget U d M₀ A CW Bt Kb Db Kf p
  let Bstate := localizedStateBudget U Bt Kb Db Kf
  let b' := U.δ/2
  let G₁ := A+2*CW*(1+2*M₀)
  let G₂ := d+b'^2+1+M₀*(6+detuningWidth U)*(1+b')^3
  let Df₀ := G₁*gaussianBudget 2 (max p 2)+G₂*(4/b'^2+2/((2/3)*b'^2))^3
  have Bt0 := zero_le_one.trans Bt1
  have Kb0 := zero_le_one.trans box.bound_one
  have bv := original_signed_local_budget_valid (av := av) U valid dp Bt1 Kb0 Db0 Kf0 K0 C0 ap M00 A0 CW0 Mv0 afp Mf0 Dproj0 p
  have Hp : 0<H := mul_pos small.positive rp
  have S0 : 0≤Bstate := localizedStateBudget_nonneg U Bt0 Kb0 Db0 Kf0
  have D00 : Df₀≤D := by change Df₀≤Df₀+Bstate; linarith only [S0]
  have jets := actual_flow_first_radius_jet hn hj valid pair data ap ap' rp read.radius_one read.expanding dp K0 C0
    M00 A0 CW0 majorant domain hl hc window w
  have profile (x : ℝ) (hx : x∈innerInterval U r) :
      |f x-(foldParabola x+r*radiusGraphJet J w x)|≤b₀.state*r^2*(1+x)^b₀.exponent ∧
      |slope x-(2*x+r*radiusGraphJetSlope J w x)|≤b₀.slope*r^2*(1+x)^(b₀.exponent+1) := by
    have e := jets x hx
    refine ⟨?_,?_⟩
    · exact e.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right D00 (sq_nonneg r)) (by have := hx.1; positivity))
    · apply e.2.trans
      change (4*Df₀+G₁)*r^2*(1+x)^(q+1)≤(4*D+G₁)*r^2*(1+x)^(q+1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [D00]) (sq_nonneg r))
        (by have := hx.1; positivity)
  have flow := actual_flow_spatial box hn hj rp Kf0 hl (pair.actual.selected.wings w)
    (pair.actual.estimates w) read.flow read.regular read.derivative_bound
  have normal := actual_normal_projection_of_readback box hj hn pair vertical rp small.positive ap avp Bt0 K0 C0 Mv0 Db0 Kf0 hl pref read
  obtain ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,columns,loc,_,mesh,cells,_,_,_,_,_,_⟩ := pref.transport
  obtain ⟨k',z',N',v',chain',Nk',Np',stop',first',nodes',cols',_,colErr,_⟩ := normal
  obtain ⟨eq,same⟩ := unique k z k' z' chain chain'
  subst k'
  have NN := first_prefix_length_unique Nk Nk' same ⟨stop,stop'⟩ first first'
  subst N'
  have veq (x : ℝ) (hx : x∈innerInterval U r) : v x=v' x :=
    normal_column_unique (columns x hx).1 (cols' x hx).1 (columns x hx).2.2.2 (cols' x hx).2
  apply local_signed_bound_of_unique_prefix chain Nk stop first nodes (unique k z · · chain)
    (fun x hx => ⟨(columns x hx).1,(columns x hx).2.2.2⟩)
  dsimp only
  intro j hjN
  let t := z j
  let s := z (j+1)
  have ht := nodes j hjN.le
  have hs := nodes (j+1) (by omega)
  have actualState : |m t-(foldParabola t+r*radiusGraphJet J w t)|≤D*r^2*(1+t)^q := by
    have e := (jets t ht).1
    change |f t-(foldParabola t+r*radiusGraphJet J w t)|≤Df₀*r^2*(1+t)^q at e
    have b := loc j hjN.le
    change |m t-f t|≤Bstate*r^2*(1+t)^5 at b
    have a := pow_le_pow_right₀ (show 1≤1+t by linarith only [ht.1]) (show 5≤q by dsimp [q]; omega)
    have bb := b.trans (mul_le_mul_of_nonneg_left a (by positivity : 0≤Bstate*r^2))
    exact ((abs_sub_le _ _ _).trans (add_le_add bb e)).trans_eq (by change _=(Df₀+Bstate)*r^2*(1+t)^q; ring)
  have avg := colErr j hjN
  have t' := same j (hjN.le.trans Nk)
  have s' := same (j+1) ((by omega : j+1≤N).trans Nk)
  rw [← t',← s',← veq t ht,← veq s hs] at avg
  have er := actual_signed_cell_uniform_bound b₀ bv box hΩ hn hj rp dp small da ep lp region ord row inv wt data.coeff
    hc hl window field qB poly read chain (hjN.trans_le Nk) ht hs profile
    (fun x hx => ⟨(flow x hx).1,(flow x hx).2.1,(flow x hx).2.2.1,(flow x hx).2.2.2.1⟩)
    actualState (mesh j hjN) (columns t ht).2.2.1 (columns s hs).2.2.1 (by simpa only [normalFoldPolynomial,b₀,originalSignedLocalBudget,t,s] using avg)
    (cells j hjN).2.2.2
  change |signedLocalRemainder J T w r H F m f slope v t s|≤A₀*H^3*r^2*(1+s)^p₀
  calc
    _ ≤ b₀.error s*H^3*r^2 := er
    _ = b₀.error s*(H^3*r^2) := by ring
    _ ≤ (A₀*(1+s)^p₀)*(H^3*r^2) :=
      mul_le_mul_of_nonneg_right (budget s hs.1) (show 0≤H^3*r^2 by positivity)
    _ = A₀*H^3*r^2*(1+s)^p₀ := by ring

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
