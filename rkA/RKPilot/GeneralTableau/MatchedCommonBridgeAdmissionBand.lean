module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeSection
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! R21. The original two physical stage branches on the closed
admission band, with strict graph room, forward drift, an actual
base secant and reversal of contained RK edges. These properties
are uniform on the given canonical chart and involve no selection
of an auxiliary numerical graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def bridgeOpposite : Wing→Wing
  | .attracting => .repelling
  | .repelling => .attracting

theorem bridge_opposite_sign (w : Wing) : (bridgeOpposite w).sign = -w.sign := by
  cases w <;> norm_num [bridgeOpposite,Wing.sign]

theorem bridge_opposite_table {n : ℕ} (T : Table n) (w : Wing) :
    oriented T (bridgeOpposite w)=inverseTable (oriented T w) := by
  cases w
  · rfl
  · change T=inverseTable (inverseTable T)
    ext <;> simp [inverseTable]

theorem physical_radius_step_sign (w : Wing) (p q : Plane) :
    w.sign*(q.1-p.1)=radius w p-radius w q := by
  cases w <;> simp [Wing.sign,OverlapOrbit.radius,outward]; ring

/-- The common band estimates use physical input and target
points, not a completed base map outside its agreement set. -/
structure CanonicalAdmissionBand {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ)
    (U : Uniform) (d r h D F : ℝ) : Prop where
  room : ∀ p : Plane, |p.1|≤2*U.δ → |dividedHeight φ (r^2) p|≤1 → p∈U.graphRegion
  branchLaw : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane,
    |p.1|≤2*U.δ → |dividedHeight φ (r^2) p|≤1 → ∀ y,
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L))
        U.stageRegion w.sign h p y ↔ y=advance T (canonicalDatum ρ) d (r^2) h L w p
  drift : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane,
    |p.1|≤2*U.δ → |dividedHeight φ (r^2) p+1/2|≤1/64 →
    let y := advance T (canonicalDatum ρ) d (r^2) h L w p
    radius w p-radius w y∈Icc (h*r^2/8) (3*(h*r^2))
  growth : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p : Plane,
    |p.1|≤2*U.δ → |dividedHeight φ (r^2) p+1/2|≤1/64 → 0<radius w p →
    let y := advance T (canonicalDatum ρ) d (r^2) h L w p
    |dividedHeight φ (r^2) y+1/2|≤|dividedHeight φ (r^2) p+1/2|+F*h*r^2
  baseSecant : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p q : Plane,
    |p.1|≤2*U.δ → |q.1|≤2*U.δ → |dividedHeight φ (r^2) p|≤1 → |dividedHeight φ (r^2) q|≤1 →
    let x := advance T (canonicalDatum ρ) d (r^2) h L w p
    let y := advance T (canonicalDatum ρ) d (r^2) h L w q
    |(x.1-p.1)-(y.1-q.1)|≤D*h*r^2*max |p.1-q.1| |dividedHeight φ (r^2) p-dividedHeight φ (r^2) q|
  reverse : ∀ w L, L∈Icc U.Llo U.Lhi → ∀ p q : Plane,
    p∈U.graphRegion → q∈U.graphRegion →
    branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h p q →
    ∀ y, branch (oriented T (bridgeOpposite w)) (vector (canonicalDatum ρ) (r^2) (r^2*L))
      U.stageRegion (bridgeOpposite w).sign h q y ↔ y=p

/-- Uniform estimates also on the zero and outer boundary faces,
with the opposite branch and strict graph-region membership. -/
theorem uniform_canonical_admission_band {ρ : Radii} (F : Family) {U : Uniform}
    {φ : ℝ→ℝ} {d : ℝ} (valid : U.valid) (dp : 0<d)
    (crit : critical (canonicalDatum ρ) U φ) (graph : U.graphRegion=ball 0 (d/2))
    (region : U.stageRegion=ball 0 d) (curve : ∀ x, |x|≤3*U.δ→φ x=x^2) :
    ∃ R>0, ∃ H>0, ∃ D>0, ∃ Kforce>0, R≤1 ∧ H≤1 ∧
      ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ θ : F.Param,
        CanonicalAdmissionBand (ρ:=ρ) (F.atParam θ) φ U d r h D Kforce := by
  have δp := valid.1
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  have width (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) : |l|≤W := abs_le.mpr
    ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  let P := 2*U.δ+W+3
  have P1 : 1≤P := by dsimp [P]; linarith only [δp,Wp]
  have Pp := zero_lt_one.trans_le P1
  have pb (p : State) (xb : |p.1.1|≤2*U.δ) (lb : p.1.2∈Icc U.Llo U.Lhi) (vb : |p.2|≤1) :
      ‖p‖≤P := by
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨xb.trans (by dsimp [P]; linarith), (width _ lb).trans (by dsimp [P]; linarith)⟩,
      vb.trans P1⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P P1
  obtain ⟨Kphy,Kphy1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Kphyp := zero_lt_one.trans_le Kphy1
  have Btp := zero_lt_one.trans_le Bt1
  let Cn := bridgeNormalRemainderBudget P Bt (2*Bt*Ks)
  have Cnp : 0<Cn := by unfold Cn bridgeNormalRemainderBudget bridgeNormalStageBudget; positivity
  have criticalRoom : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U.δ) (2*U.δ) := ⟨by linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  let margin := d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖
  have marginp : 0<margin := sub_pos.mpr criticalRoom
  let R := min 1 (min (margin/2) (d/8))
  have Rp : 0<R := by unfold R; positivity
  let H := min 1 (min (1/(4*Bt*Ks)) (min (U.δ/(Bt*Ks)) (min (1/(8*Bt*P))
    (min (1/(2*Bt*Kphy)) (min (d/(4*Bt*Kphy)) (min (1/(16*(Bt*Ks)^2)) (min (1/Cn) (1/(4*U.δ)))))))))
  have Hp : 0<H := by unfold H; positivity
  have faces : H≤1 ∧ H≤1/(4*Bt*Ks) ∧ H≤U.δ/(Bt*Ks) ∧ H≤1/(8*Bt*P) ∧
      H≤1/(2*Bt*Kphy) ∧ H≤d/(4*Bt*Kphy) ∧ H≤1/(16*(Bt*Ks)^2) ∧ H≤1/Cn ∧ H≤1/(4*U.δ) := by
    have e : H≤H := le_rfl
    simpa only [H,le_min_iff] using e
  obtain ⟨hOne,hKs,hMove,hPs,hPhy,hStay,hEuler,hCn,hδ⟩ := faces
  have rOne : R≤1 := min_le_left ..
  refine ⟨R,Rp,H,Hp,2*Bt*Ks,by positivity,W+Cn,by positivity,rOne,hOne,?_⟩
  intro r hr h hh θ
  have rp := hr.1
  have hp := hh.1
  have r1 := hr.2.trans rOne
  have h1 := hh.2.trans hOne
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νmargin := νr.trans (hr.2.trans ((min_le_right ..).trans (min_le_left ..) : R≤margin/2))
  have νball := νr.trans (hr.2.trans ((min_le_right ..).trans (min_le_right ..) : R≤d/8))
  have sm : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans hKs); nlinarith only [e]
  have smP : h*Bt*(4*P)≤1/2 := by
    have e := (le_div_iff₀ (show 0<8*Bt*P by positivity)).mp (hh.2.trans hPs); nlinarith only [e]
  have smPhy : h*Bt*Kphy≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Bt*Kphy by positivity)).mp (hh.2.trans hPhy); nlinarith only [e]
  have stay : h*Bt*Kphy≤d/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Kphy by positivity)).mp (hh.2.trans hStay); nlinarith only [e]
  have move : h*Bt*Ks≤U.δ := by
    have e := (le_div_iff₀ (show 0<Bt*Ks by positivity)).mp (hh.2.trans hMove); nlinarith only [e]
  have cSmall : Cn*h≤1 := by
    have e := (le_div_iff₀ Cnp).mp (hh.2.trans hCn); linarith only [e]
  have hδ' : 4*h*U.δ≤1 := by
    have e := (le_div_iff₀ (show 0<4*U.δ by positivity)).mp (hh.2.trans hδ); nlinarith only [e]
  have eSmall : h*(Bt*Ks)^2≤1/16 := by
    have e := (le_div_iff₀ (show 0<16*(Bt*Ks)^2 by positivity)).mp (hh.2.trans hEuler); nlinarith only [e]
  let T := F.atParam θ
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,_,_,_,_,_⟩ := tables θ
  have ord (w : Wing) : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have row (w : Wing) : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt (w : Wing) : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have τabs (w : Wing) : |w.sign*h|=h := by
    rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul,abs_of_pos hp]
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨νp.le,ν1⟩
  have physicalRoom (p : State) (xb : |p.1.1|≤2*U.δ) (vb : |p.2|≤1) :
      ‖chartInput φ (r^2) p.2 p.1‖<d/2 := by
    have crv := curve p.1.1 (xb.trans (by linarith))
    have b : ‖((p.1.1,φ p.1.1):Plane)‖≤‖((2*U.δ,(2*U.δ)^2):Plane)‖ := by
      rw [crv,Prod.norm_def,Prod.norm_def]
      change max |p.1.1| |p.1.1^2|≤max |2*U.δ| |(2*U.δ)^2|
      rw [abs_of_nonneg (sq_nonneg p.1.1),abs_of_nonneg (sq_nonneg (2*U.δ)),abs_of_pos (by positivity : 0<2*U.δ)]
      exact max_le_max xb (by have a := pow_le_pow_left₀ (abs_nonneg _) xb 2; rwa [sq_abs] at a)
    have eq : chartInput φ (r^2) p.2 p.1=(p.1.1,φ p.1.1)+((0:ℝ),r^2*p.2) := by
      refine Prod.ext ?_ rfl
      change p.1.1=p.1.1+0; ring
    rw [eq]
    have j := norm_add_le ((p.1.1,φ p.1.1):Plane) ((0:ℝ),r^2*p.2)
    have v : ‖((0:ℝ),r^2*p.2)‖≤r^2 := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left vb (sq_nonneg r)).trans_eq (mul_one _)
    have nm : r^2≤margin/2 := νmargin
    unfold margin at nm
    linarith only [j,b,v,nm,criticalRoom]
  let divide := fun (L : ℝ) (p : Plane) => ((p.1,L),dividedHeight φ (r^2) p)
  have src (L : ℝ) (p : Plane) : chartInput φ (r^2) (divide L p).2 (divide L p).1=p := by
    refine Prod.ext rfl ?_
    dsimp [divide,chartInput,liftHeight,dividedHeight]
    field_simp [rp.ne']; ring
  have bound (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (p : Plane) (hp : ‖p‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*L) p‖≤Kphy :=
    (phys (r^2) ⟨νp.le,ν1⟩ L (width _ hl) p hp).value
  have vl (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (q s : Plane) (hq : ‖q‖≤d) (hs : ‖s‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*L) q-vector (canonicalDatum ρ) (r^2) (r^2*L) s‖≤Kphy*‖q-s‖ := by
    have j := phys (r^2) ⟨νp.le,ν1⟩ L (width _ hl)
    exact (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=> (j x (by simpa using hx)).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (j x (by simpa using hx)).bound 1 (by decide))
      (show s∈closedBall 0 d by simpa using hs) (show q∈closedBall 0 d by simpa using hq)
  have raw (w : Wing) (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) (p : Plane) (xb : |p.1|≤2*U.δ)
      (vb : |dividedHeight φ (r^2) p|≤1) :
      let y := advance T (canonicalDatum ρ) d (r^2) h l w p
      (∀ dest, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*l)) U.stageRegion w.sign h p dest↔dest=y) ∧
      dividedEndpoint φ (r^2) (p.1,l) y=scaledDividedMap (oriented T w) (r^2) (w.sign*h) (divide l p) := by
    let q := divide l p
    have pbd := pb q xb hl vb
    have read := canonical_bridge_scaled_readback (T:=T) (w:=w) (p:=q) νp hp.le dp Bt1 Ks1 Kphy1
      (physicalRoom q xb vb).le νball (curve _ (xb.trans (by linarith))) (fun x hx=>curve x (by
        have a := abs_add_le (x-p.1) p.1
        rw [sub_add_cancel] at a
        have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
        nlinarith only [a,hx,xb,b,move])) sm smPhy stay (row w) (wt w)
        (sbd q (by linarith)) (fun u v hu hv=>by simpa using slip q q (by linarith) (by linarith) u v hu hv)
        (bound l hl) (vl l hl)
    change (∀ dest, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*l))
      (ball 0 d) w.sign h (chartInput φ (r^2) q.2 q.1) dest↔
      dest=advance T (canonicalDatum ρ) d (r^2) h l w (chartInput φ (r^2) q.2 q.1)) ∧
      dividedEndpoint φ (r^2) (p.1,l) (advance T (canonicalDatum ρ) d (r^2) h l w (chartInput φ (r^2) q.2 q.1))=
        scaledDividedMap (oriented T w) (r^2) (w.sign*h) q at read
    rw [show chartInput φ (r^2) q.2 q.1=p from src l p] at read
    rw [region]
    exact read
  have vbound (p : Plane) (e : |dividedHeight φ (r^2) p+1/2|≤1/64) : |dividedHeight φ (r^2) p|≤1 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2]⟩
  constructor
  · intro p xb vb
    rw [graph,mem_ball,dist_zero_right,← src 0 p]
    exact physicalRoom (divide 0 p) xb vb
  · intro w l hl p xb vb
    exact (raw w l hl p xb vb).1
  · intro w l hl p xb e
    let q := divide l p
    have vb := vbound p e
    have pbd := pb q xb hl vb
    have j := scaled_stage_euler (T:=oriented T w) (ord w) Ks1 Bt1
      (by rw [τabs w]; exact sm) (row w) (wt w)
      (sbd q (by linarith)) (fun u v hu hv=>by simpa using slip q q (by linarith) (by linarith) u v hu hv)
    have dr := canonical_scaled_bridge_drift (T:=oriented T w) (w:=w) (p:=q) (Bt:=Bt) (K:=Ks) νp.le hp.le e eSmall (by rw [τabs w] at j; exact j)
    have read := (raw w l hl p xb vb).2
    change outward w*(p.1-(scaledDividedMap (oriented T w) (r^2) (w.sign*h) q).1.1)∈Icc _ _ at dr
    rw [←read] at dr
    change outward w*p.1-outward w*(advance T (canonicalDatum ρ) d (r^2) h l w p).1∈Icc _ _
    rw [←mul_sub]; exact dr
  · intro w l hl p xb e pos
    let q := divide l p
    have vb := vbound p e
    have pbd := pb q xb hl vb
    have j := canonical_bridge_normal_remainder_line (T:=oriented T w) (p:=q) (a:=0) νp.le ν1 hp.le h1
      (τabs w) P1 Bt1 Ks1 pbd (by simp) sm smP (ord w) (row w) (wt w) sbd slip sreg
    have rem : |(scaledDividedMap (oriented T w) (r^2) (w.sign*h) q).2-q.2-(w.sign*h)*bridgeNormalRate (r^2) q|≤
        Cn*h^2*(|q.1.1| * |q.2+1/2|+r^2) := by
      simpa [Cn,bridgeDirectionalWeight,Real.norm_eq_abs] using j.value
    have u : radius w p≤2*U.δ := by
      cases w <;> simp [OverlapOrbit.radius,outward] at pos ⊢ <;> linarith only [(abs_le.mp xb).1,(abs_le.mp xb).2]
    change outward w*q.1.1≤2*U.δ at u
    change 0<outward w*q.1.1 at pos
    have dr := canonical_scaled_bridge_damping (T:=oriented T w) (w:=w) (p:=q) (C:=Cn) (W:=W)
      νp.le hp.le h1 Cnp.le Wp.le pos
      (by nlinarith only [mul_le_mul_of_nonneg_left u (show 0≤2*h by positivity),hδ']) cSmall (width _ hl) rem
    have read := (raw w l hl p xb vb).2
    rw [←read] at dr
    change |dividedHeight φ (r^2) (advance T (canonicalDatum ρ) d (r^2) h l w p)+1/2|≤|q.2+1/2|+(W+Cn)*h*r^2
    exact dr.trans (by nlinarith only [mul_nonneg (mul_nonneg hp.le pos.le) (abs_nonneg (q.2+1/2))])
  · intro w l hl p q xp xq vp vq
    let A := scaledStageOutput (oriented T w) (r^2) (w.sign*h)
    have a := pb (divide l p) xp hl vp
    have b := pb (divide l q) xq hl vq
    have j := scaled_stage_output_regular (T:=oriented T w) (ν:=r^2) (τ:=w.sign*h) P1 Ks1 Bt1
      (by rw [τabs w]; exact sm) (row w) (wt w) sbd slip sreg
    have L : ‖A (divide l p)-A (divide l q)‖≤(2*h*Bt*Ks)*‖divide l p-divide l q‖ :=
      (convex_closedBall (0:State) P).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx=>(j x (by simpa using hx)).1.differentiableAt (by simp))
        (fun x hx=>by rw [← τabs w]; exact (j x (by simpa using hx)).2.2)
        (show divide l q∈closedBall 0 P by simpa using b)
        (show divide l p∈closedBall 0 P by simpa using a)
    have xp' : (advance T (canonicalDatum ρ) d (r^2) h l w p).1=p.1+r^2*(A (divide l p)).1 :=
      congrArg (fun z : State=>z.1.1) (raw w l hl p xp vp).2
    have xq' : (advance T (canonicalDatum ρ) d (r^2) h l w q).1=q.1+r^2*(A (divide l q)).1 :=
      congrArg (fun z : State=>z.1.1) (raw w l hl q xq vq).2
    dsimp only
    rw [xp',xq',add_sub_cancel_left,add_sub_cancel_left,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have v := (norm_fst_le (A (divide l p)-A (divide l q))).trans L
    change |(A (divide l p)).1-(A (divide l q)).1|≤_ at v
    have ne : ‖divide l p-divide l q‖=max |p.1-q.1| |dividedHeight φ (r^2) p-dividedHeight φ (r^2) q| := by
      simp [divide,Prod.norm_def,Real.norm_eq_abs]
    rw [ne] at v
    exact (mul_le_mul_of_nonneg_left v (sq_nonneg r)).trans_eq (by ring)
  · intro w l hl p q pin qin br
    have pn : ‖p‖≤d/2 := by rw [graph,mem_ball,dist_zero_right] at pin; exact pin.le
    have qn : ‖q‖≤d/2 := by rw [graph,mem_ball,dist_zero_right] at qin; exact qin.le
    let V := vector (canonicalDatum ρ) (r^2) (r^2*l)
    have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
    have re : A06.RowBound (inverseTable (oriented T w)).1 Bt := by rw [←bridge_opposite_table]; exact row _
    obtain ⟨path⟩ := stage_path (oriented T w) V dp hp.le Bt1 Kphy1 (row w) smPhy stay
      (bound l hl) (vl l hl) p pn
    obtain ⟨rev⟩ := stage_path (inverseTable (oriented T w)) V dp hp.le Bt1 Kphy1 re smPhy stay
      (bound l hl) (vl l hl) q qn
    rw [region] at br
    have eq := (path.branch_iff sg hp.le le_rfl q).mp br
    have edge := path.reverse sg hp.le le_rfl (eq ▸ rev)
    rw [←eq] at edge
    intro y
    rw [region,bridge_opposite_table,bridge_opposite_sign]
    have un := rev.branch_iff (by simpa using sg : |-w.sign|=1) hp.le le_rfl
    exact (un y).trans (by rw [←(un p).mp edge])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
