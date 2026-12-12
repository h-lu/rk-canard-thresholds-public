module
public import RKPilot.GeneralTableau.IndependentWingRectangle

/-! The universal comparison part of reference-a05 Theorem A(i).
The original independent admissibility predicates quantify over
genuine flow and RK selections. Full admission of the constructed
reference witnesses, hence the nonemptiness part of A(i), is not
proved here. The references are used only through their previously
verified inner traces, branches, stopped chains and sharp law. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp
open ActualGluedWingReadback CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped ContDiff
noncomputable section

theorem weaken_field_tolerance {ρ Ω : Radii} {G : Set (Data ρ)} {b K η η' : ℝ}
    (box : FieldBox Ω ρ G b K η) (le : η≤η') : FieldBox Ω ρ G b K η' :=
  ⟨box.radius_pos,box.radius_le_one,box.bound_one,box.contained,box.bounded,box.lipschitz,box.origin,
    fun J hJ p q ε e lam l eq hp hq =>
      (box.transverse J hJ p q ε e lam l eq hp hq).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

/-- A reference value shield transfers to the literal split and hence
to a root of the admitted selection; the derivative loss in this
transfer is paid by reducing the radius, not by pairing the steps. -/
theorem root_from_wing_shields {ρ : Radii} {J : Data ρ} {U : Uniform} {φ : ℝ→ℝ}
    {r CW c Bll Q κ lam₀ : ℝ} {S S₀ : Selection}
    (valid : U.valid) (rp : 0<r) (CWp : 0<CW) (cp : 0<c) (Bll0 : 0≤Bll)
    (win : ∀ L, |L-center J|≤(2*CW)*r→L∈Ioo U.Llo U.Lhi)
    (ref : ReferenceSplit U r c (2*Bll*r^3) S₀) (root₀ : root J S₀ r CW lam₀)
    (ad : admittedGraphs U φ r S 4 U.graphBound)
    (shield : ∀ L∈Icc U.Llo U.Lhi, ∀ w, |S.u w 0 L-S₀.u w 0 L|≤(Q/2)*Real.exp (-κ/r^2))
    (width : 2*r^4≤U.Lhi-U.Llo)
    (margin : Q*Real.exp (-κ/r^2)<c*CW*r^4)
    (derSmall : 2*(Q*Real.exp (-κ/r^2))/r^4+(2*U.graphBound+2*Bll*r^3)*r^4≤(c/2)*r^3) :
    ∃ lam, simple J S r (2*CW) (c/2) lam ∧ |lam-lam₀|≤(Q/c)/r*Real.exp (-κ/r^2) := by
  have value (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      |detuningSplit S r L-detuningSplit S₀ r L|≤Q*Real.exp (-κ/r^2) :=
    (split_value_from_wings rp (shield L hl)).trans_eq (by ring)
  obtain ⟨_,lam,root,dist⟩ := admitted_root_transfer valid rp CWp cp (by positivity) win ref root₀ ad value
    margin (pow_pos rp 4) width derSmall
  exact ⟨lam,root,dist.trans_eq (by ring)⟩

set_option maxHeartbeats 4000000 in
/-- Independent-admission universal law, with flow roots chosen before
the numerical tableau and step. Constants, the common domain and the
two independent upper faces precede every fold and both selections.

The two existence clauses for roots are implications from literal
flowOK / mapOK. They are not existence clauses for those classes.
In particular this theorem does not promote the parent's partial
reference selection to a C_x^4 C_L^2 admitted selection. -/
theorem uniform_displacement_of_independent_admissions {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G) (F : Family) :
    ∃ R>0, ∃ H>0, ∃ P>0, ∃ Q>0, ∃ κ>0, ∃ c>0, ∃ CW>0,
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ,
      U.valid ∧ (∀ J∈G, critical J U (φ J)) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r→L∈Ioo U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R,
        (∀ f, flowOK U (φ J) J r f →
          ∃ lamf, simple J f r CW c lamf ∧
            ∀ θ : F.Param, ∀ h∈Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
              ∃ lamm, simple J m r CW c lamm ∧
                |lamm-lamf-coefficient J (F.atParam θ)*h^2*r^4|≤P*h^2*r^5+(Q/r)*Real.exp (-κ/r^2)) ∧
        (∀ θ : F.Param, ∀ h∈Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∃ lamm, simple J m r CW c lamm) := by
  obtain ⟨Bt,Bt1,tables⟩ := A06.family_bounds F
  have Bt0 := zero_le_one.trans Bt1
  let η := 1/(128*Bt)
  have ep : 0<η := by have := zero_lt_one.trans_le Bt1; positivity
  have tiny : Bt*η≤1/128 := by
    have nz := (zero_lt_one.trans_le Bt1).ne'
    dsimp [η]; field_simp [nz]; ring_nf; exact le_rfl
  have ηweak : η≤1/128 := by
    have e := mul_le_mul_of_nonneg_right Bt1 ep.le
    linarith only [e,tiny]
  obtain ⟨b,Kb,tight⟩ := field_box hΩ hn ep
  let box := weaken_field_tolerance tight ηweak
  obtain ⟨Dr,_,rates⟩ := uniform_rate_derivative hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (b/8)
  have bp := tight.radius_pos
  have smaller (i : Fin 4) : 0<Ω' i ∧ Ω' i<ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R₀,R₀p,hf,hfp,h₀,hh₀,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt',Bt'1,Kb',Kb'1,Db',Db'1,Bs,Bs1,Ks,Ks1,Ds,Ds1,
    U,φ,d,dp,θ₀,b',b'p,Asigned,Asigned0,psigned,P_root,Prp,Q_root,Qrp,
    box',da',tables',params',valid,region,crit,margin,win,dom,coef,selected⟩ :=
    uniform_actual_sharp_local_displacement smaller hn F 0 0
  let k := c/2
  have kp : 0<k := half_pos cp
  have Kf0 := zero_le_one.trans Kf1
  have Kb0 := zero_le_one.trans tight.bound_one
  have probe : ((d/2,0):Plane)∈U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have da : d≤b/2 := by
    have p := dom R₀ ⟨R₀p,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    have e : d/2<b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b/8)) : ‖coords (d/2,0) (R₀^2) (R₀^2*U.Llo) 0‖<b/8)
    linarith only [e,bp]
  have params (r : ℝ) (hr : r∈Ioc 0 R₀) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      r^2≤b/2 ∧ |r^2*L|≤b/2 := by
    have p := dom r hr L hl _ probe
    have e : r^2<b/8 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using
      ((p 2).trans_le (min_le_right (Ω 2) (b/8)))
    have f : |r^2*L|<b/8 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs] using
      ((p 3).trans_le (min_le_right (Ω 3) (b/8)))
    exact ⟨by linarith only [e,bp],by linarith only [f,bp]⟩
  let Qf := flowShieldAmplitude U d Kb Kf
  let Qm := mapShieldAmplitude U Bt Kb Kf d
  let Qs := 2*(Qf+Qm)+1
  let κ := min (flowShieldDecay U) (shieldDecay U)
  have Qf0 : 0≤Qf := by unfold Qf flowShieldAmplitude; positivity
  have Qm0 : 0≤Qm := by unfold Qm mapShieldAmplitude; positivity
  have Qsp : 0<Qs := by unfold Qs; positivity
  have dfp : 0<flowShieldDecay U := by unfold flowShieldDecay; have := valid.1; have := valid.2.2.2.2.1; positivity
  have dmp : 0<shieldDecay U := by unfold shieldDecay comparisonExponent; have := valid.1; positivity
  have κp : 0<κ := lt_min dfp dmp
  obtain ⟨R,hr,tests⟩ := admission_radius_rectangle (U := U) (R₀ := R₀) (Q := Qs) (κ := κ) (c := k)
    valid R₀p Qsp.le κp kp CWp Bllp.le
  obtain ⟨H,hh,hTests⟩ := admission_step_rectangle (U := U) (H₀ := h₀)
    valid Bt1 tight.bound_one Kf0 hh₀.1
  let Q := Q_root+2*Qs/k
  have Qp : 0<Q := by unfold Q; positivity
  have rad {r : ℝ} (h : r∈Ioc 0 R) : r∈Ioc 0 R₀ :=
    ⟨h.1,h.2.trans (hr.2.trans (by linarith only [R₀p]))⟩
  have newWin (J : Data ρ) (hj : J∈G) (r : ℝ) (h : r∈Ioc 0 R) (L : ℝ)
      (hl : |L-center J|≤(2*CW)*r) : L∈Ioo U.Llo U.Lhi := by
    apply win J hj R₀ ⟨R₀p,le_rfl⟩
    have e := mul_le_mul_of_nonneg_left (h.2.trans hr.2) CWp.le
    nlinarith only [hl,e]
  refine ⟨R,hr.1,H,hh.1,P_root,Prp,Q,Qp,κ,κp,k/2,half_pos kp,2*CW,by positivity,U,φ,valid,crit,
    (fun r hr L hl p hp i => (dom r (rad hr) L hl p hp i).trans_le (min_le_left ..)),newWin,?_⟩
  intro J hj r hR
  have rp := hR.1
  have ⟨r1,rd,rw,bracket,derSmall⟩ := tests r hR
  have wide : 2*r≤U.δ/2 := by linarith only [rd,valid.1]
  have rq : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have domF (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) := params r (rad hR) L hl
  obtain ⟨Y,lamf₀,pair,numeric⟩ := selected J hj r (rad hR)
  obtain ⟨reg,db,_⟩ := rates J hj
  have ref (w : Wing) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ReferenceSlice J U w b d r L Kb Kf (Y w) :=
    selected_reference_slice box hΩ hn hj valid (crit J hj) region dp da rp r1 Kf0 hl (domF L hl).1 (domF L hl).2
      (pair.transverse.actual.selected.wings w) (pair.transverse.actual.estimates w) reg db
  have ef : Real.exp (-flowShieldDecay U/r^2)≤Real.exp (-κ/r^2) := by
    apply Real.exp_le_exp.mpr
    have k : κ≤flowShieldDecay U := min_le_left ..
    exact div_le_div_of_nonneg_right (neg_le_neg k) (sq_nonneg r)
  have em : Real.exp (-shieldDecay U/r^2)≤Real.exp (-κ/r^2) := by
    apply Real.exp_le_exp.mpr
    have k : κ≤shieldDecay U := min_le_right ..
    exact div_le_div_of_nonneg_right (neg_le_neg k) (sq_nonneg r)
  have flowCapture (f : Selection) (hf : flowOK U (φ J) J r f) :
      ∃ lamf, simple J f r (2*CW) (k/2) lamf ∧
        |lamf-lamf₀|≤(Qs/k)/r*Real.exp (-κ/r^2) := by
    apply root_from_wing_shields valid rp CWp kp Bllp.le (newWin J hj r hR)
      (reference_split_flow pair.transverse valid rp cp) pair.matching.simpleRoot.1 hf.1 ?_ rw bracket derSmall
    intro L hl w
    have e := admitted_flow_shield (w := w) box hj valid region da rp r1 Kf0 hl (domF L hl).1 (domF L hl).2 hf (ref w L hl)
    have b : Qf≤Qs/2 := by dsimp [Qs]; linarith only [Qm0]
    have err := e.trans ((mul_le_mul_of_nonneg_left ef Qf0).trans
      (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le))
    simpa [innerFlowReading] using err
  have numericCapture (θ : F.Param) (h : ℝ) (ht : h∈Ioc 0 H) :
      ∃ lamm₀, |lamm₀-lamf₀-coefficient J (F.atParam θ)*h^2*r^4|≤
        P_root*h^2*r^5+(Q_root/r)*Real.exp (-κ/r^2) ∧
        ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∃ lamm, simple J m r (2*CW) (k/2) lamm ∧
            |lamm-lamm₀|≤(Qs/k)/r*Real.exp (-κ/r^2) := by
    obtain ⟨small,loss,space⟩ := hTests h ht
    have cap : 3*(h*r)≤U.δ/(4*r) := by
      apply (le_div_iff₀ (by positivity : 0<4*r)).mpr
      have a := mul_le_of_le_one_left (sq_nonneg r) small.upper
      nlinarith only [a,rq,rd]
    obtain ⟨S,e,asₕ,N,y,lamm₀,_,actual,compared,root,moments,loc,sharp⟩ :=
      numeric θ h ⟨ht.1,ht.2.trans hh.2⟩
    let T := F.atParam θ
    let M₀ := gluedSelection T J (φ J) U d r h S asₕ N
    have rInv : r≤1/r := (le_div_iff₀ rp).mpr (by nlinarith only [rq,r1])
    have error : |lamm₀-lamf₀-coefficient J T*h^2*r^4|≤
        P_root*h^2*r^5+(Q_root/r)*Real.exp (-κ/r^2) := by
      refine sharp.trans (add_le_add (le_refl _) ?_)
      have b := mul_le_mul (mul_le_mul_of_nonneg_left rInv Qrp.le) em (Real.exp_pos _).le
        (by positivity : 0≤Q_root*(1/r))
      simpa only [mul_one_div] using b
    refine ⟨lamm₀,error,?_⟩
    intro m hm
    have ms := reference_split_map (fun w => (actual w).1) root valid rp
    apply root_from_wing_shields valid rp CWp kp Bllp.le (newWin J hj r hR) ms root.simpleRoot.1 hm.1 ?_
      rw bracket derSmall
    intro L hl w
    have b : Qm≤Qs/2 := by dsimp [Qs]; linarith only [Qf0]
    obtain ⟨row,inv,wt⟩ := tables θ
    have E := admitted_map_shield (M₀ := M₀) (w := w) tight hΩ hn hj ep.le
      (ηweak.trans (by norm_num)) Bt0 tiny valid region dp (da.trans (by linarith only [bp]))
      rp r1 wide Kf0 ((domF L hl).1.trans (by linarith only [bp])) ((domF L hl).2.trans (by linarith only [bp]))
      small row inv wt (F.order θ.1 θ.2) loss space cap hm hl (ref w L hl)
      (by
        obtain ⟨k,z,ch,_⟩ := (actual w).2 L hl 0 ⟨le_rfl,(half_pos valid.1).le⟩
        exact ⟨k,z,ch⟩)
    exact E.trans ((mul_le_mul_of_nonneg_left em Qm0).trans (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le))
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨lamf,froot,ferr⟩ := flowCapture f hf
    refine ⟨lamf,froot,?_⟩
    intro θ h ht m hm
    obtain ⟨lamm₀,referr,mtransfer⟩ := numericCapture θ h ht
    obtain ⟨lamm,mroot,merr⟩ := mtransfer m hm
    refine ⟨lamm,mroot,?_⟩
    have e := abs_add_le (lamm₀-lamf₀-coefficient J (F.atParam θ)*h^2*r^4) ((lamm-lamm₀)-(lamf-lamf₀))
    rw [show lamm₀-lamf₀-coefficient J (F.atParam θ)*h^2*r^4+((lamm-lamm₀)-(lamf-lamf₀)) =
      lamm-lamf-coefficient J (F.atParam θ)*h^2*r^4 by ring] at e
    exact e.trans (by
      have b := (abs_sub (lamm-lamm₀) (lamf-lamf₀)).trans (add_le_add merr ferr)
      unfold Q
      linarith only [b,referr,show (Q_root+2*Qs/k)/r*Real.exp (-κ/r^2) =
        Q_root/r*Real.exp (-κ/r^2)+2*((Qs/k)/r*Real.exp (-κ/r^2)) by ring])
  · intro θ h ht m hm
    obtain ⟨_,_,tr⟩ := numericCapture θ h ht
    obtain ⟨lam,root,_⟩ := tr m hm
    exact ⟨lam,root⟩

end
end RKPilot.SmallStep.CompactFold.IndependentWings
