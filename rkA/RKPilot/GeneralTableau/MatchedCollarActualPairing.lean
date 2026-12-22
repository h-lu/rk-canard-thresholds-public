module
public import RKPilot.GeneralTableau.MatchedCollarBridgePairing
import all RKPilot.GeneralTableau.MatchedCollarValue

/-! Actual admitted pairing on the fixed physical sections, and the precise
second-order consistency issue of the existing completion. These are
step-first estimates, not the matched collar claim in StatementA. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
  OverlapOrbit CoupledTransport.SelectedWing ActualDetuningReadback EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The frozen S2 completion has an Euler normal exterior, not an exact
time-map exterior. Its half-step/full-step discrepancy is an exact
quadratic, even though the physical RK tableau is order two.
This concerns the ambient completion, not its invariant graph. -/
theorem blended_exterior_half_step_defect {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {d ν h A κ C : ℝ}
    {a1 : 1 ≤ A} {χ : Plane → ℝ} {E Ehalf : ℝ → Plane ≃ₜ Plane}
    {P Phalf : Plane → ℝ → ℝ} {D Dhalf : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    (full : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (half : coupledChart T J φ U w d ν (h/2) A κ C a1 χ Ehalf Phalf Dhalf)
    {z : Plane} {v : ℝ} (zero : χ z = 0) (band : |v| ≤ A)
    (hp : 0 < h) (kp : 0 < κ) (small : κ*h ≤ 1) (vne : v ≠ 0) :
    E v z = z ∧ Ehalf v z = z ∧ Ehalf (Phalf z v) z = z ∧
      Phalf z (Phalf z v) - P z v = κ^2*h^2*v/4 ∧
      Dhalf (Dhalf (z,v)) ≠ D (z,v) := by
  have baseFull (u : ℝ) : E u z = z := by
    rw [full.fixed.cutoff,zero]; simp
  have baseHalf (u : ℝ) : Ehalf u z = z := by
    rw [half.fixed.cutoff,zero]; simp
  have normalFull : P z v = (1-κ*h)*v := by
    have eq := (full.normal_formula z).1 v (by linarith only [band])
    simpa only [zero,zero_mul,add_zero] using eq
  have normalHalf (u : ℝ) (hu : |u|≤A) : Phalf z u = (1-κ*(h/2))*u := by
    have eq := (half.normal_formula z).1 u (by linarith only [hu])
    simpa only [zero,zero_mul,add_zero] using eq
  have halfBand : |Phalf z v| ≤ A := by
    rw [normalHalf v band,abs_mul,abs_of_nonneg (by nlinarith only [small])]
    exact (mul_le_of_le_one_left (abs_nonneg v) (by nlinarith only [mul_nonneg hp.le kp.le])).trans band
  have eq : Phalf z (Phalf z v) - P z v = κ^2*h^2*v/4 := by
    rw [normalHalf _ halfBand,normalHalf v band,normalFull]
    ring
  refine ⟨baseFull v,baseHalf v,baseHalf _,eq,?_⟩
  intro same
  have readHalf : Dhalf (z,v) = (z,Phalf z v) := by rw [half.forward,baseHalf]
  rw [readHalf,half.forward,baseHalf,full.forward,baseFull] at same
  have s := congrArg Prod.snd same
  change Phalf z (Phalf z v) = P z v at s
  rw [s,sub_self] at eq
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ kp.ne') (pow_ne_zero _ hp.ne')) vne)
    (by norm_num)) eq.symm

private theorem physical_paste_regularity {U : Uniform} {φ : ℝ → ℝ} {r P : ℝ}
    {f : Selection} (valid : U.valid) (rp : 0 < r) (r1 : r ≤ 1) (P1 : 1 ≤ P)
    (adm : admittedGraphs U φ r f 4 U.graphBound)
    (curve : ∀ x, |x| < 3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (w : Wing) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    let I := collar U.δ w ∪ bridge U.δ w
    let g := fun x => f.paste U.δ w x L
    ContDiffOn ℝ 2 g I ∧
    (∀ x ∈ I, |derivWithin g I x| ≤ P+U.graphBound) ∧
    (∀ x ∈ I, ∀ y ∈ I, |derivWithin g I y-derivWithin g I x| ≤ (P+U.graphBound)*|y-x|) := by
  have hjb (x : ℝ) (hx : x∈collar U.δ w) := curve x
    ((collar_coordinate_bound valid w hx).trans_lt (by linarith only [valid.1]))
  have hφ : ContDiffOn ℝ (4:ℕ∞ω) φ (collar U.δ w) := fun x hx =>
    ((hjb x hx).regular.of_le (by decide)).contDiffWithinAt
  have huni := collar_uniqueDiff valid w
  have hcongr (x : ℝ) (hx : x∈collar U.δ w) :
      derivWithin φ (collar U.δ w) x = deriv φ x :=
    ((hjb x hx).regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin (huni x hx)
  have hφ1 (x : ℝ) (hx : x∈collar U.δ w) : |derivWithin φ (collar U.δ w) x|≤P := by
    rw [hcongr x hx,← iteratedDeriv_one]
    exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 x).trans ((hjb x hx).bound 1 (by decide))
  have hφ2 (x : ℝ) (hx : x∈collar U.δ w) :
      |derivWithin (derivWithin φ (collar U.δ w)) (collar U.δ w) x|≤P := by
    rw [derivWithin_congr hcongr (hcongr x hx)]
    have diff : DifferentiableAt ℝ (deriv φ) x := by
      have hd := ((hjb x hx).regular.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
      rw [show deriv φ = fun z => fderiv ℝ φ z 1 from funext fun z => by
        rw [fderiv_eq_smul_deriv,smul_eq_mul,one_mul]]
      exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp x hd
    rw [diff.hasDerivAt.hasDerivWithinAt.derivWithin (huni x hx),
      show deriv (deriv φ) x = iteratedDeriv 2 φ x by rw [iteratedDeriv_succ,iteratedDeriv_one]]
    exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 x).trans ((hjb x hx).bound 2 (by decide))
  obtain ⟨reg,slope,lip⟩ := paste_first_deriv_lip_of_admittedGraphs valid (by decide : 2≤4) rp r1
    valid.2.2.1.le (zero_le_one.trans P1) adm hφ hφ1 hφ2 hl
  exact ⟨reg,slope,fun x hx y hy => lip y hy x hx⟩

set_option maxHeartbeats 3000000 in
/-- One full physical RK selection paired to one flow selection, on the
same fixed StatementA geometry. The first-entry strips and all fixed
bridge targets (including x=0) are the actual graph readings.
The collar rate is uniform O(h*r^2); the bridge rate is only fixed-r O(h).
The original universal root comparison remains on this geometry. -/
theorem theorem_a_ii_actual_first_entry_and_bridge_pairing {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ j, 0 < Ω j ∧ Ω j < ρ j) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ P_root > (0:ℝ), ∃ Q_root > (0:ℝ), ∃ κ > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ A ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ W ≥ (1:ℝ),
      ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ Q ≥ (1:ℝ), ∃ ℓ > (0:ℝ), ∃ B > (0:ℝ), ∃ B_pair > (0:ℝ), ∃ D ≥ (1:ℝ),
      ∃ B_enh > (0:ℝ), ∃ ℓ_enh > (0:ℝ), ∃ Bt ≥ (1:ℝ), ∃ Kf ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ P ≥ (1:ℝ),
      let U' := bridgeAdmissionGeometry U (P+max B D)
      let β := fun r => bridgePairBudget U r Bt Kf (P+U'.graphBound) B_pair
      U.valid ∧ U'.valid ∧ U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
      U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ p ∈ U'.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Ioo U'.Llo U'.Lhi) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        ∃ (Sf : Wing → Plane → ℝ) (f : Selection),
          flowOK U' (φ J) J r f ∧ enhanced U' (φ J) J r B_enh ℓ_enh f ∧
          (∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            f.m w = (fun x L => φ J x+r^2*Sf w (x,L))) ∧
          (∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
            ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
              (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
              let T := F.atParam θ
              let m := gluedSelection T J (φ J) U d r h S a N
              mapOK U' (φ J) J T r h m ∧
              (∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
                (∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N w L+1, ∀ t ∈ Icc (3*U.δ/4) (a w L),
                  let p := point T J (φ J) w d r h (S w) i (t,L)
                  p=(p.1,m.paste U.δ w p.1 L)) ∧
                (∀ L ∈ Icc U.Llo U.Lhi, m.u w 0 L=y w L) ∧
                ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a w L), ∀ i ≤ N w L+1,
                  let q := scaledPhase T J (φ J) w d r h (S w) i
                  ∃ ch : TargetChart q (t,L), ContDiffAt ℝ 7 ch.phase (target q (t,L)) ∧
                    ContDiffAt ℝ 7 ch.height (target q (t,L)) ∧
                    ∀ k ≤ 7, ‖iteratedFDeriv ℝ k ch.height (target q (t,L))‖≤D) ∧
              (∀ w z, |S w z-Sf w z|≤B_pair*h) ∧
              (∀ w, ∀ L ∈ Icc U'.Llo U'.Lhi,
                (∀ x ∈ collar U'.δ w, |m.m w x L-f.m w x L|≤B_pair*h*r^2) ∧
                (∀ x ∈ collarFirstEntry U' w r h, |m.m w x L-f.m w x L|≤B_pair*h*r^2) ∧
                (∀ x ∈ bridge U'.δ w, |m.u w x L-f.u w x L|≤β r*h) ∧
                |y w L-f.u w 0 L|≤β r*h)) ∧
          (∀ f₀, flowOK U' (φ J) J r f₀ →
            ∃ lamf, simple J f₀ r CW c lamf ∧
              ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m₀, mapOK U' (φ J) J (F.atParam θ) r h m₀ →
                ∃ lamm, simple J m₀ r CW c lamm ∧
                  |lamm-lamf-coefficient J (F.atParam θ)*h^2*r^4|≤
                    P_root*h^2*r^5+(Q_root/r)*Real.exp (-κ/r^2)) ∧
          (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m₀, mapOK U' (φ J) J (F.atParam θ) r h m₀ →
            ∃ lamm, simple J m₀ r CW c lamm) := by
  classical
  obtain ⟨b,Kf,field⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  let Ω' : Radii := fun j => min (Ω j) (b/4)
  have smallΩ (j : Fin 4) : 0<Ω' j ∧ Ω' j<ρ j :=
    ⟨lt_min (hΩ j).1 (by have := field.radius_pos; positivity), (min_le_left ..).trans_lt (hΩ j).2⟩
  obtain ⟨R,Rp,H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,
    C,Cp,K,Kp,Q,Q1,ℓ,ℓp,B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,
    U,φ,d,dp,P,P1,valid,valid',region,graph,lo,hi,crit,curve,dom,win,select⟩ :=
    uniform_paired_flow_on_common_geometry smallΩ hn F
  obtain ⟨Bt,Bt1,tables⟩ := A06.family_bounds F
  let cap := P+max B D
  let U' := bridgeAdmissionGeometry U cap
  let R' := min R 1
  let H' := min H (min (1/(2*Bt*Kf)) (d/(4*Bt*Kf)))
  have Rp' : 0<R' := lt_min Rp zero_lt_one
  have Hp' : 0<H' := lt_min Hp (by have := field.bound_one; positivity)
  have inR {r : ℝ} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have inH {h : ℝ} (hh : h∈Ioc 0 H') : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have probe : ((d/2,0):Plane) ∈ U'.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have da : d≤b := by
    have p := (dom R ⟨Rp,le_rfl⟩ U'.Llo ⟨le_rfl,valid'.2.1.le⟩ _ probe 0).trans_le (min_le_right ..)
    have q : d/2<b/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using p
    linarith only [q,field.radius_pos]
  refine ⟨R',Rp',H',Hp',Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,
    C,Cp,K,Kp,Q,Q1,ℓ,ℓp,B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,Bt,Bt1,Kf,field.bound_one,
    U,φ,d,dp,P,P1,valid,valid',region,graph,lo,hi,crit,
    (fun r hr L hl p hp j => (dom r (inR hr) L hl p hp j).trans_le (min_le_left ..)),
    (fun J hj r hr => win J hj r (inR hr)),?_⟩
  intro J hj r hr
  obtain ⟨Sf,f,hflow,henh,fdata,maps,roots,numroots⟩ := select J hj r (inR hr)
  have r1 : r≤1 := hr.2.trans (min_le_right ..)
  refine ⟨Sf,f,hflow,henh,fdata,?_,?_,?_⟩
  · intro θ h hh
    obtain ⟨S,e,a,N,y,hm,data,pair⟩ := maps θ h (inH hh)
    let T := F.atParam θ
    let m := gluedSelection T J (φ J) U d r h S a N
    refine ⟨S,e,a,N,y,hm,data,pair,?_⟩
    intro w L hl
    have coll (x : ℝ) (_hx : x∈collar U.δ w) : |m.m w x L-f.m w x L|≤Bpair*h*r^2 := by
      rw [(fdata w).2]
      change |φ J x+r^2*S w (x,L)-(φ J x+r^2*Sf w (x,L))|≤Bpair*h*r^2
      rw [show φ J x+r^2*S w (x,L)-(φ J x+r^2*Sf w (x,L))=
        r^2*(S w (x,L)-Sf w (x,L)) by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (pair w (x,L)) (sq_nonneg r)).trans_eq (by ring)
    have bridgeBound : ∀ x ∈ bridge U'.δ w,
        |m.u w x L-f.u w x L|≤bridgePairBudget U r Bt Kf (P+U'.graphBound) Bpair*h := by
      have co := dom r (inR hr) L hl _ probe
      have p : r^2<b/4 := by
        simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using
          ((co 2).trans_le (min_le_right (Ω 2) (b/4)))
      have q : |r^2*L|<b/4 := by
        simpa [coords,Complex.norm_real,Real.norm_eq_abs] using
          ((co 3).trans_le (min_le_right (Ω 3) (b/4)))
      have slice := field_slice hΩ hn field (by norm_num) hj
        ⟨sq_nonneg r,pow_le_one₀ hr.1.le r1⟩
        (by linarith only [p,field.radius_pos]) (by linarith only [q,field.radius_pos])
      have pos : 0<Bt*Kf := mul_pos (zero_lt_one.trans_le Bt1) (zero_lt_one.trans_le field.bound_one)
      have step1 : h*Bt*Kf≤1/2 := by
        have caph := (hh.2.trans (min_le_right .. : H'≤_)).trans (min_le_left ..)
        nlinarith only [(le_div_iff₀ (by nlinarith only [pos] : 0<2*Bt*Kf)).mp caph]
      have step2 : h*Bt*Kf≤d/4 := by
        have caph := (hh.2.trans (min_le_right .. : H'≤_)).trans (min_le_right ..)
        nlinarith only [(le_div_iff₀ (by nlinarith only [pos] : 0<4*Bt*Kf)).mp caph]
      obtain ⟨row,inv,wt⟩ := tables θ
      have stage : AdmissionStageBox T (vector J (r^2) (r^2*L)) d h Bt Kf :=
        ⟨dp,hh.1.le,Bt1,field.bound_one,row,inv,wt,step1,step2,
          fun p hp => slice.bounded p (hp.trans da),
          fun p q hp hq => slice.lip p q (hp.trans da) (hq.trans da)⟩
      obtain ⟨reg,slope,lip⟩ := physical_paste_regularity valid' hr.1 r1 P1 hflow.1 (curve J hj) w hl
      exact retained_bridge_value_pair valid hr.1 hh.1 Bpairp.le
        (by have := valid'.2.2.1; linarith only [P1,this] : 0≤P+U'.graphBound)
        region graph hflow hm (F.order θ.1 θ.2) (curve J hj)
        w (data w).1 hl stage ((data w).2.1 L hl) coll reg slope lip
    refine ⟨coll,fun x hx => coll x hx.1,bridgeBound,?_⟩
    have zero : (0:ℝ) ∈ bridge U'.δ w := by
      rw [bridge_radius_iff,mul_zero]; exact ⟨le_rfl,valid'.1.le⟩
    rw [← (data w).2.2.1 L hl]
    exact bridgeBound 0 zero
  · intro f₀ hf
    obtain ⟨lamf,root,cmp⟩ := roots f₀ hf
    exact ⟨lamf,root,fun θ h hh m₀ hm => cmp θ h (inH hh) m₀ hm⟩
  · exact fun θ h hh m₀ hm => numroots θ h (inH hh) m₀ hm

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

