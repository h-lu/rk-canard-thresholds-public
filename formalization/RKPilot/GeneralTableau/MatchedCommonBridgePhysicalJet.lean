module
public import RKPilot.GeneralTableau.MatchedCommonBridgeCellJet
import all RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.MatchedCommonBridgePhysicalStep

/-! The differentiated cell is the literal physical RK image.
Use the same stage ball and an open source germ inside the
canonical chart, so the derivative is of the actual selector. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem bridge_image_readback {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ}
    {d ν h L : ℝ} {w : Wing} {q : Plane}
    (read : originalMap T (canonicalDatum ρ) φ w d ν h (bridgeCellInput w L q)=
      scaledDividedMap (oriented T w) ν (w.sign*h) (bridgeCellInput w L q)) :
    image T (canonicalDatum ρ) φ w d ν h L q=canonicalScaledCell T w ν h L q := by
  exact congrArg (fun z : State=>(outward w*z.1.1,z.2)) read

/-- Uniform physical cell jets throughout the *given* retained tube.
Only the positive radius and step faces are decreased; this theorem
makes no new choice of critical graph, physical ball, launch or section. -/
theorem uniform_canonical_bridge_celljets {ρ : Radii} (F : Family) {U : Uniform}
    {φ : ℝ→ℝ} {d Kheight : ℝ} (valid : U.valid) (dp : 0<d) (Kh0 : 0≤Kheight)
    (crit : critical (canonicalDatum ρ) U φ) (graph : U.graphRegion=ball 0 (d/2))
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2) :
    ∃ R>0, ∃ H>0, ∃ C>0, R≤1 ∧ H≤1 ∧
      ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ θ : F.Param, ∀ w : Wing, ∀ L∈Icc U.Llo U.Lhi,
        JetTube (F.atParam θ) (canonicalDatum ρ) φ U w d r h L Kheight C := by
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
  let C := 2*Bt*Ks+2*Kheight+Cn*(Kheight+2)
  have Cp : 0<C := by unfold C; positivity
  have criticalRoom : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U.δ) (2*U.δ) := ⟨by linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  let margin := d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖
  have marginp : 0<margin := sub_pos.mpr criticalRoom
  let R := min 1 (min margin (d/8))
  have Rp : 0<R := by unfold R; positivity
  let H := min 1 (min (1/(4*Bt*Ks)) (min (U.δ/(Bt*Ks)) (min (1/(8*Bt*P))
    (min (1/(2*Bt*Kphy)) (min (d/(4*Bt*Kphy)) (min (1/(2*Cn)) (1/(2*U.δ))))))))
  have Hp : 0<H := by unfold H; positivity
  have faces : H≤1 ∧ H≤1/(4*Bt*Ks) ∧ H≤U.δ/(Bt*Ks) ∧ H≤1/(8*Bt*P) ∧
      H≤1/(2*Bt*Kphy) ∧ H≤d/(4*Bt*Kphy) ∧ H≤1/(2*Cn) ∧ H≤1/(2*U.δ) := by
    have e : H≤H := le_rfl
    simpa only [H,le_min_iff] using e
  obtain ⟨hOne,hKs,hMove,hPs,hPhy,hStay,hCn,hδ⟩ := faces
  have rOne : R≤1 := min_le_left ..
  refine ⟨R,Rp,H,Hp,C,Cp,rOne,hOne,?_⟩
  intro r hr h hh θ w l hl
  have rp := hr.1
  have hp := hh.1
  have r1 := hr.2.trans rOne
  have h1 := hh.2.trans hOne
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νmargin := νr.trans (hr.2.trans ((min_le_right ..).trans (min_le_left ..) : R≤margin))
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
  have cSmall : 2*Cn*h≤1 := by
    have e := (le_div_iff₀ (show 0<2*Cn by positivity)).mp (hh.2.trans hCn); linarith only [e]
  have hδ' : 2*h*U.δ≤1 := by
    have e := (le_div_iff₀ (show 0<2*U.δ by positivity)).mp (hh.2.trans hδ); nlinarith only [e]
  let T := F.atParam θ
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,_,_,_,_,_⟩ := tables θ
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨νp.le,ν1⟩
  have physicalRoom (p : State) (xb : |p.1.1|≤2*U.δ) (vb : |p.2|≤1) :
      ‖chartInput φ (r^2) p.2 p.1‖≤d/2 := by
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
    have nm : r^2≤d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖ := νmargin
    linarith only [j,b,v,nm]
  have og : |outward w|=1 := by cases w <;> norm_num [outward]
  have xb (q : Plane) (qu : q.1∈Ioo 0 U.δ) : |(bridgeCellInput w l q).1.1|≤2*U.δ := by
    unfold bridgeCellInput base
    simp only [abs_mul,og,one_mul,abs_of_pos qu.1]
    linarith only [qu.2,δp]
  have physical (q : Plane) (qu : q.1∈Ioo 0 U.δ) (qv : |q.2|≤1) :
      image T (canonicalDatum ρ) φ w d (r^2) h l q=canonicalScaledCell T w (r^2) h l q := by
    let p := bridgeCellInput w l q
    have px := xb q qu
    have pd := pb p px hl qv
    have j := phys (r^2) ⟨νp.le,ν1⟩ l (width _ hl)
    have vl (q s : Plane) (hq : ‖q‖≤d) (hs : ‖s‖≤d) :
        ‖vector (canonicalDatum ρ) (r^2) (r^2*l) q-vector (canonicalDatum ρ) (r^2) (r^2*l) s‖≤Kphy*‖q-s‖ :=
      (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx=> (j x (by simpa using hx)).regular.differentiableAt (by decide))
        (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (j x (by simpa using hx)).bound 1 (by decide))
        (show s∈closedBall 0 d by simpa using hs) (show q∈closedBall 0 d by simpa using hq)
    have read := canonical_bridge_scaled_readback (T:=T) (w:=w) (p:=p) νp hp.le dp Bt1 Ks1 Kphy1
      (physicalRoom p px qv) νball (curve _ (px.trans (by linarith))) (fun x hx=>curve x (by
        have a := abs_add_le (x-p.1.1) p.1.1
        rw [sub_add_cancel] at a
        have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
        nlinarith only [a,hx,px,b,move])) sm smPhy stay row wt
        (sbd p (by linarith)) (fun u v hu hv=>by simpa using slip p p (by linarith) (by linarith) u v hu hv)
        (fun q hq=>(j q hq).value) vl
    exact bridge_image_readback read.2
  intro q qu qe
  have nz : (base w l q.1).1≠0 := by
    cases w <;> simp [base,outward,qu.1.ne']
  have center := canonical_bridge_gamma (ρ:=ρ) (φ:=φ) (δ:=U.δ) (L:=l) curve
    ((xb q qu).trans_lt (by linarith only [δp])) nz
  change collarGamma (canonicalDatum ρ) φ (base w l q.1)= -(1/2) at center
  rw [center] at qe
  have height : |q.2+1/2|≤Kheight*r := by simpa only [sub_neg_eq_add] using qe.trans (min_le_right ..)
  have tube : |q.2+1/2|≤1/128 := by simpa only [sub_neg_eq_add] using qe.trans (min_le_left ..)
  have vb : |q.2|<1 := abs_lt.mpr
    ⟨by linarith only [(abs_le.mp tube).1],by linarith only [(abs_le.mp tube).2]⟩
  have qbd := pb (bridgeCellInput w l q) (xb q qu) hl vb.le
  have timeRoom : 2*h*q.1≤1 := by
    nlinarith only [hδ',mul_le_mul_of_nonneg_left qu.2.le (show 0≤2*h by positivity)]
  have scaled := canonical_scaled_cell_jet (T:=T) (w:=w) rp r1 hp h1 P1 Bt1 Ks1 Kh0 qbd qu.1 height
    (tube.trans (by norm_num)) sm smP ord row wt sbd slip sreg cSmall timeRoom
  have near : image T (canonicalDatum ρ) φ w d (r^2) h l =ᶠ[𝓝 q] canonicalScaledCell T w (r^2) h l := by
    have ux : ∀ᶠ b : Plane in 𝓝 q, b.1∈Ioo 0 U.δ :=
      continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds qu)
    have uv : ∀ᶠ b : Plane in 𝓝 q, |b.2|<1 :=
      ((continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const vb)
    filter_upwards [ux,uv] with b bu bv
    exact physical b bu bv.le
  exact ⟨near.differentiableAt_iff.mpr scaled.regular,
    fun a=>by rw [near.fderiv_eq]; exact scaled.projection a,
    by rw [near.fderiv_eq]; exact scaled.forcing,
    by rw [near.fderiv_eq]; exact scaled.normal⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
