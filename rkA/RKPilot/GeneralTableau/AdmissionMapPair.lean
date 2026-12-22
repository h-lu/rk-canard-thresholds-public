module
public import RKPilot.GeneralTableau.AdmissionMapWing
import all RKPilot.GeneralTableau.Collar

/-! Close literal numerical map admission on the common physical
geometry of the high-jet bridge pair. Only the independent upper
faces of its positive rectangle are reduced after that selection. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings
open scoped ContDiff Topology
noncomputable section

/-- The common divided state/parameter bound used in the final
positive-source Taylor estimate. No relation between r and h. -/
def admissionMapStrip (U : Uniform) (M : ℝ) : ℝ :=
  let W := |U.Llo|+|U.Lhi|
  1+M*(1+W)+W

/-- Independent radius face: allow a uniform quadratic field remainder
of at most r²/32. -/
def admissionMapRadius (R D strip : ℝ) : ℝ :=
  min R (min 1 (1/(32*D*strip^2)))

/-- Independent step face: a collar buffer, stage travel and contraction,
the last-cell secant budget, and the strict positive-tube drift slack. -/
def admissionMapStep (H δ d Bt Kf cap strip : ℝ) : ℝ :=
  min H (min (δ/(8*Bt*Kf)) (min (d/(4*Bt*Kf)) (min (1/(2*Bt*Kf))
    (min (1/(96*Bt*Kf*cap)) (1/(64*Bt^2*Kf*(Kf*strip)))))))

variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 2500000 in
/-- The parent's actual high-jet flow and RK graphs, now with literal
mapOK, on its unchanged bridgeAdmissionGeometry. The graph cap,
closed intervals, physical stage and graph regions, and original
tableau family are kept. All the same high-jet and phase readbacks
are retained, with no new assumption about an admitted witness. -/
theorem uniform_actual_high_map_pair (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0, ∃ D≥(1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      let U' := bridgeAdmissionGeometry U (P+max B D)
      U.valid ∧ U'.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧
      (∀ J∈G, critical J U' (φ J)) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U'.Llo U'.Lhi, ∀ p∈U'.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U'.Llo U'.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R,
        (∃ (Sf : Wing→Plane→ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
          ∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            Zf.m w=(fun x L => φ J x+r^2*Sf w (x,L))) ∧
        ∀ θ : F.Param, ∀ h∈Ioc 0 H,
          ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane) (a : Wing→ℝ→ℝ)
            (N : Wing→ℝ→ℕ) (y : Wing→ℝ→ℝ),
            let T := F.atParam θ
            let Z := gluedSelection T J (φ J) U d r h S a N
            mapOK U' (φ J) J T r h Z ∧
            ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N w L+1, ∀ t∈Icc (3*U.δ/4) (a w L),
                let p := point T J (φ J) w d r h (S w) i (t,L)
                p=(p.1,Z.paste U.δ w p.1 L)) ∧
              (∀ L∈Icc U.Llo U.Lhi, Z.u w 0 L=y w L) ∧
              ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a w L), ∀ i≤N w L+1,
                let q := scaledPhase T J (φ J) w d r h (S w) i
                ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
                  ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
                  ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D := by
  classical
  obtain ⟨b,Kf,field⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  obtain ⟨Df,df1,rates⟩ := uniform_rate_derivative hΩ hn field
  -- Choose the pair in a compactly interior analytic box before the
  -- common physical geometry is selected. No subsequent stage-region
  -- or graph-region enlargement/replacement is used.
  let Ω' : Radii := fun j => min (Ω j) (b/4)
  have hΩ' (j : Fin 4) : 0<Ω' j ∧ Ω' j<ρ j :=
    ⟨lt_min (hΩ j).1 (by have := field.radius_pos; positivity),(min_le_left ..).trans_lt (hΩ j).2⟩
  obtain ⟨R,Rp,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,valid',region,graph,lo,hi,crit,dom,win,select⟩ :=
    uniform_actual_high_glued_pair hΩ' hn F CW
  obtain ⟨Bt,bt1,tables⟩ := A06.family_bounds F
  let cap := P+max B D
  let U' := bridgeAdmissionGeometry U cap
  let width := |U.Llo|+|U.Lhi|
  let strip := admissionMapStrip U M
  have cap1 : 1≤cap := by dsimp [cap]; linarith only [p1,d1,le_max_right B D]
  have width0 : 0≤width := by dsimp [width]; positivity
  have stripEq : strip=1+M*(1+width)+width := rfl
  have strip1 : 1≤strip := by rw [stripEq]; nlinarith only [width0,mp,mul_nonneg mp.le width0]
  have htBound : M*(1+width)+1/64≤strip := by rw [stripEq]; linarith only [width0]
  have detBound : width≤strip := by rw [stripEq]; nlinarith only [mp,mul_nonneg mp.le width0]
  have lbound {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) : |L|≤width := by
    apply abs_le.mpr
    dsimp [width]
    constructor
    · linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi]
    · linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]
  have kp' := zero_lt_one.trans_le field.bound_one
  have btp := zero_lt_one.trans_le bt1
  have stripp := zero_lt_one.trans_le strip1
  have capp := zero_lt_one.trans_le cap1
  have dfp := zero_lt_one.trans_le df1
  let R' := admissionMapRadius R Df strip
  let H' := admissionMapStep H U.δ d Bt Kf cap strip
  have Rp' : 0<R' := by dsimp [R',admissionMapRadius]; positivity
  have Hp' : 0<H' := by dsimp [H',admissionMapStep]; have := valid.1; positivity
  have rfaces : R'≤R ∧ R'≤1 ∧ R'≤1/(32*Df*strip^2) := by
    have t : R'≤R' := le_rfl
    simpa only [R',admissionMapRadius,le_min_iff] using t
  have hfaces : H'≤H ∧ H'≤U.δ/(8*Bt*Kf) ∧ H'≤d/(4*Bt*Kf) ∧ H'≤1/(2*Bt*Kf) ∧
      H'≤1/(96*Bt*Kf*cap) ∧ H'≤1/(64*Bt^2*Kf*(Kf*strip)) := by
    have t : H'≤H' := le_rfl
    simpa only [H',admissionMapStep,le_min_iff] using t
  obtain ⟨rR,r1,rSmall⟩ := rfaces
  obtain ⟨hH,hBuffer,hMargin,hSmall,hSecant,hRate⟩ := hfaces
  have oldR {r : ℝ} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans rR⟩
  have oldH {h : ℝ} (hh : h∈Ioc 0 H') : h∈Ioc 0 H := ⟨hh.1,hh.2.trans hH⟩
  have probe : ((d/2,0):Plane)∈U'.stageRegion := by
    change ((d/2,0):Plane)∈U.stageRegion
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have boxRoom : d/2≤b/4 := by
    have t := (dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe) 0
    have t' : d/2<b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
        using (t.trans_le (min_le_right (Ω 0) (b/4)))
    exact t'.le
  have da : d≤b := by linarith only [boxRoom,field.radius_pos]
  refine ⟨R',Rp',H',Hp',A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,valid',region,graph,lo,hi,crit,
    (fun r hr L hl p hp j => (dom r (oldR hr) L hl p hp j).trans_le (min_le_left ..)),
    (fun J hj r hr => win J hj r (oldR hr)),?_⟩
  intro J hj r hr
  obtain ⟨flow,chooseMap⟩ := select J hj r (oldR hr)
  refine ⟨flow,?_⟩
  intro θ h hh
  obtain ⟨S,e,a,N,y,ad,data⟩ := chooseMap θ h (oldH hh)
  let T := F.atParam θ
  let Z := gluedSelection T J (φ J) U d r h S a N
  have rOne : r≤1 := hr.2.trans r1
  have rSq : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right rOne hr.1.le]
  have νpos : r^2∈Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,rSq.trans rOne⟩
  have remSmall : Df*strip^2*r^2≤1/32 := by
    have capR := (le_div_iff₀ (by positivity : 0<32*Df*strip^2)).mp (hr.2.trans rSmall)
    nlinarith only [capR,mul_le_mul_of_nonneg_left rSq (by positivity : 0≤Df*strip^2)]
  have buffer : h*Bt*Kf≤U.δ/8 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<8*Bt*Kf)).mp (hh.2.trans hBuffer)]
  have margin : h*Bt*Kf≤d/4 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp (hh.2.trans hMargin)]
  have contraction : h*Bt*Kf≤1/2 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp (hh.2.trans hSmall)]
  have secantSmall : 2*h*Bt*Kf*cap≤1/48 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<96*Bt*Kf*cap)).mp (hh.2.trans hSecant)]
  have rateSmall : 2*Bt^2*Kf*h*(Kf*strip)≤1/32 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<64*Bt^2*Kf*(Kf*strip))).mp (hh.2.trans hRate)]
  obtain ⟨row,inv,wt⟩ := tables θ
  obtain ⟨reg,_,rateLip⟩ := rates J hj
  refine ⟨S,e,a,N,y,?_,data⟩
  refine ⟨ad,?_⟩
  intro w
  dsimp only
  intro x hx L hl
  have param : r^2≤b/4 ∧ |r^2*L|≤b/4 := by
    have co := dom r (oldR hr) L hl _ probe
    have l₂ : r^2<b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
        using (co 2).trans_le (min_le_right (Ω 2) (b/4))
    have l₃ : |r^2*L|<b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs]
        using (co 3).trans_le (min_le_right (Ω 3) (b/4))
    exact ⟨l₂.le,l₃.le⟩
  let V := vector J (r^2) (r^2*L)
  have slice := field_slice hΩ hn field (by norm_num) hj ⟨νpos.1.le,νpos.2⟩
    (param.1.trans (by linarith only [field.radius_pos])) (param.2.trans (by linarith only [field.radius_pos]))
  have box : AdmissionStageBox T V d h Bt Kf :=
    ⟨dp,hh.1.le,bt1,field.bound_one,row,inv,wt,contraction,margin,
      fun p hp => slice.bounded p (hp.trans da),
      fun p q hp hq => slice.lip p q (hp.trans da) (hq.trans da)⟩
  have g := (data w).1
  let top := point T J (φ J) w d r h (S w) (N w L) (3*U.δ/4,L)
  let bottom := point T J (φ J) w d r h (S w) (N w L+1) (3*U.δ/4,L)
  have low : 3*U.δ/4∈Icc (3*U.δ/4) (a w L) := ⟨le_rfl,(g.family.length_pos L hl).le⟩
  have domTop := g.domain L hl (N w L) le_rfl _ low
  have topB : top.1∈bridge U.δ w := (bridge_radius_iff w).mpr ⟨domTop.source.1.le,domTop.source.2⟩
  have topRead : top=(top.1,Z.paste U.δ w top.1 L) := (data w).2.1 L hl (N w L) (by omega) _ low
  have topRoom : ‖top‖≤d/2 := topRead ▸ admitted_graph_half_room ad graph w (Or.inr topB) hl
  have absTop : |top.1|≤U.δ := bridge_coordinate_bound valid w topB
  have nonzero : top.1≠0 := by
    intro z
    have pos := domTop.source.1
    change 0<outward w*top.1 at pos
    rw [z,mul_zero] at pos
    exact (lt_irrefl _ pos)
  have critDom : top.1∈Icc (-2*U.δ) (2*U.δ) := by
    obtain ⟨al,ar⟩ := abs_le.mp absTop
    exact ⟨by linarith only [al,valid.1],by linarith only [ar,valid.1]⟩
  have criticalLaw := (crit J hj).2.2 top.1 critDom
  have criticalRoom : ‖criticalPoint (φ J) top.1‖≤b/4 := by
    have room := criticalLaw.2
    change ((top.1,φ J top.1):Plane)∈U.graphRegion at room
    rw [graph,mem_ball_zero_iff] at room
    change ‖(((top.1,φ J top.1),0):Plane×Plane)‖≤b/4
    exact norm_prod_le_iff.mpr ⟨room.le.trans boxRoom,by rw [norm_zero]; linarith only [field.radius_pos]⟩
  have rate := positive_tube_rate field hj dfp.le strip1 mp.le reg rateLip g.reference νpos
    param.1 param.2 (topRoom.trans boxRoom) criticalRoom criticalLaw.1 absTop nonzero
    (lbound hl) htBound detBound domTop.tube remSmall
  have edge : branch (oriented T w) V (ball 0 d) w.sign h top bottom := by
    rw [← region]
    exact ((g.family.arc L hl).edge (N w L) le_rfl _ low _).mpr rfl
  have topDrift := positive_tube_branch_drift (box.orient w) hh.1 νpos.1
    (by cases w <;> norm_num [Wing.sign])
    (oriented_bounds T w (F.order θ.1 θ.2) row inv wt).2.2.2.2.1
    rate rateSmall edge
  rw [← radius_sub_sign w top bottom] at topDrift
  have law := g.wing_map_branches valid (crit J hj) region graph lo hi hr.1 hh.1 cap1 ad hl box
    buffer secantSmall ((data w).2.1 L hl) topDrift hx
  change (∃! out, branch T V U.stageRegion 1 h (x,Z.paste U.δ w x L) out) ∧
    (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (x,Z.paste U.δ w x L) pre) ∧
    (∀ out, branch T V U.stageRegion 1 h (x,Z.paste U.δ w x L) out →
      U.driftLo*h*r^2≤out.1-x ∧ out.1-x≤3*h*r^2 ∧
        (out.1∈collar U.δ w ∪ bridge U.δ w → out=(out.1,Z.paste U.δ w out.1 L))) ∧
    (∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (x,Z.paste U.δ w x L) pre →
      pre.1∈collar U.δ w ∪ bridge U.δ w → pre=(pre.1,Z.paste U.δ w pre.1 L))
  rw [lo]
  exact law

/-- Literal nonemptiness on the very geometry whose actual paired
high-jet witness was proved above. This is not a nonemptiness premise
for the earlier, independently existential comparison theorem. -/
theorem uniform_actual_full_admission_nonempty (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0,
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=3 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      FullAdmissionNonempty G F U φ R H := by
  obtain ⟨R,Rp,H,Hp,A,_,E,_,M,_,W,_,C,_,K,_,Q,_,ℓ,_,B,_,D,_,U,φ,d,dp,P,_,
    _,valid,region,graph,lo,_,crit,dom,win,select⟩ := uniform_actual_high_map_pair hΩ hn F CW
  let U' := bridgeAdmissionGeometry U (P+max B D)
  refine ⟨R,Rp,H,Hp,U',φ,d,dp,valid,region,graph,lo,rfl,crit,dom,win,?_,?_⟩
  · intro J hj r hr
    obtain ⟨Sf,Zf,law,_⟩ := (select J hj r hr).1
    exact ⟨Zf,law⟩
  · intro J hj θ r hr h hh
    obtain ⟨S,e,a,N,y,law,_⟩ := (select J hj r hr).2 θ h hh
    exact ⟨gluedSelection (F.atParam θ) J (φ J) U d r h S a N,law⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
