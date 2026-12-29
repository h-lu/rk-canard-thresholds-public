module
public import RKPilot.GeneralTableau.SharpLocalActualStages
import all RKPilot.GeneralTableau.StageMap

/-! Read the actual continued physical stages in the inner chart.
The physical travel estimate is used for the horizontal component;
the genuine slow stage equation supplies the stronger vertical
scaling. This avoids losing a factor 1/r in the divided travel. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

def selectedTravelBudget (B K P : ℝ) :=
  physicalTravelBudget B K+B*K*(P+physicalTravelBudget B K)

theorem actual_branch_scaled_sample {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {n : ℕ} {T : Table n} {w : Wing} {r h L a K B d P t : ℝ} {p q : Plane}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (hj : J ∈ G)
    (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P) (t0 : 0≤t)
    (small : StepSmall B K h) (da : d≤a/2) (ep : r^2≤a/2) (lp : |r^2*L|≤a/2)
    (pr : ‖p‖≤d)
    (ps : ‖((p,(r^2,r^2*L)):Plane × Plane)‖≤r*(P*(1+t)))
    (fast : |(parts J (r^2) (r^2*L) p).1|≤4*r^2)
    (row : A06.RowBound T.1 B) (wt : ∑ i, |T.2.1 i|≤B)
    (br : branch T (vector J (r^2) (r^2*L)) (ball 0 d) (outward w) h p q) :
    let H := h*r
    let V := scaledRates J w r L
    let X := innerRead w r p
    let Q := innerRead w r q
    ∃ Z : Fin n → Plane, Stages T.1 V H X Z ∧ Q=stepOutput T.2.1 V H X Z ∧
      (∀ i, ‖dividedStageMove H X (Z i)‖≤selectedTravelBudget B K P*(1+t)) ∧
      ‖dividedStageMove H X Q‖≤selectedTravelBudget B K P*(1+t) := by
  dsimp only
  let Vp := vector J (r^2) (r^2*L)
  let τ := outward w*h
  let H := h*r
  let A := physicalTravelBudget B K
  let W := selectedTravelBudget B K P*(1+t)
  have hp := small.positive
  have Hp : 0<H := mul_pos hp rp
  have h1 := small.upper
  have K0 := zero_le_one.trans box.bound_one
  have a0 := box.radius_pos
  have ba : d≤a := by linarith
  have r2 : r^2≤1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have slice := field_slice hΩ hn box (by norm_num) hj ⟨sq_nonneg r,r2⟩
    (ep.trans (by linarith)) (lp.trans (by linarith))
  have atime : |τ|=h := by dsimp [τ]; rw [abs_mul,outward_abs,abs_of_pos hp,one_mul]
  obtain ⟨s,_,_,path,out⟩ := br
  let Z := s h
  have stageEq : Stages T.1 Vp τ p Z := (path h ⟨hp.le,le_rfl⟩).1
  have stageRoom (i : Fin n) : ‖Z i‖≤d := (mem_ball_zero_iff.mp ((path h ⟨hp.le,le_rfl⟩).2.1 i)).le
  have output : q=stepOutput T.2.1 Vp τ p Z := out
  have Vsize : ‖Vp p‖≤(4+K)*r^2 := by
    have slow := (norm_snd_le _).trans (box.bounded J hj p (r^2) (r^2*L)
      (coords_le (pr.trans ba) (show |r^2|≤a by rw [abs_of_nonneg (sq_nonneg r)]; linarith) (lp.trans (by linarith))))
    change |(parts J (r^2) (r^2*L) p).2|≤K at slow
    rw [norm_prod_le_iff]
    refine ⟨fast.trans (by nlinarith only [mul_nonneg K0 (sq_nonneg r)]),?_⟩
    change |r^2*(parts J (r^2) (r^2*L) p).2|≤_
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left slow (sq_nonneg r)).trans (by nlinarith only [sq_nonneg r])
  have travel := actual_stage_travel B0 K0 (by rw [atime]; exact small.contraction)
    row stageEq pr stageRoom (fun x y hx hy => slice.lip x y (hx.trans ba) (hy.trans ba))
  have move (i : Fin n) : ‖Z i-p‖≤A*h*r^2 := by
    rw [atime] at travel
    exact ((travel i).trans (mul_le_mul_of_nonneg_left Vsize (by positivity))).trans_eq
      (by dsimp [A,physicalTravelBudget]; ring)
  have stageSpeed (i : Fin n) : ‖Vp (Z i)‖≤2*((4+K)*r^2) := by
    have tr := (norm_le_norm_sub_add (Vp (Z i)) (Vp p)).trans
      (add_le_add ((slice.lip _ _ ((stageRoom i).trans ba) (pr.trans ba)).trans
        (mul_le_mul_of_nonneg_left (move i) K0)) Vsize)
    have e := mul_le_mul_of_nonneg_right small.contraction (show 0≤2*((4+K)*r^2) by positivity)
    dsimp [A,physicalTravelBudget] at tr
    nlinarith only [tr,e]
  have rowMove (b : Fin n → ℝ) (wb : ∑ i, |b i|≤B) :
      ‖stepOutput b Vp τ p Z-p‖≤A*h*r^2 := by
    rw [stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,atime]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ wb (by positivity) stageSpeed) hp.le).trans_eq
      (by dsimp [A,physicalTravelBudget]; ring)
  have stageBox (p' : Plane) (p'r : ‖p'‖≤d) :
      ‖((p',(r^2,r^2*L)):Plane × Plane)‖≤a/2 := norm_prod_le_iff.mpr
    ⟨p'r.trans da,norm_prod_le_iff.mpr ⟨by simpa [abs_of_nonneg (sq_nonneg r)] using ep,lp⟩⟩
  have A0 : 0≤A := by dsimp [A,physicalTravelBudget]; positivity
  have stageSize (i : Fin n) : ‖((Z i,(r^2,r^2*L)):Plane × Plane)‖≤r*((P+A)*(1+t)) := by
    have e := norm_le_norm_sub_add ((Z i,(r^2,r^2*L)):Plane × Plane) (p,(r^2,r^2*L))
    have diff : ‖((Z i,(r^2,r^2*L)):Plane × Plane)-(p,(r^2,r^2*L))‖=‖Z i-p‖ := by simp
    rw [diff] at e
    have b : h*r^2≤r := by nlinarith only [mul_le_mul h1 r1 rp.le zero_le_one,
      mul_le_mul_of_nonneg_left (mul_le_mul h1 r1 rp.le zero_le_one) rp.le]
    nlinarith only [e,move i,ps,mul_le_mul_of_nonneg_left b A0,mul_nonneg (mul_nonneg A0 rp.le) t0]
  let C := K*(r*((P+A)*(1+t)))
  have C0 : 0≤C := by unfold C; positivity
  have slow (i : Fin n) : |(parts J (r^2) (r^2*L) (Z i)).2|≤C :=
    (original_slow_size box hΩ hn hj ((stageBox _ (stageRoom i)).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (stageSize i) K0)
  let x := innerRead w r p
  have scaledTravel (b : Fin n → ℝ) (wb : ∑ i, |b i|≤B) :
      ‖dividedStageMove H x (innerRead w r (stepOutput b Vp τ p Z))‖≤W := by
    let p' := stepOutput b Vp τ p Z
    have de : innerRead w r p'-x=innerRead w r (p'-p) := by rw [map_sub]
    have bound : ‖innerRead w r p'-x‖≤W*H := by
      rw [de,innerRead_apply,norm_prod_le_iff]
      refine ⟨?_,?_⟩
      · change |outward w*(p'.1-p.1)/r|≤W*H
        rw [abs_div,abs_of_pos rp,abs_mul,outward_abs,one_mul]
        have a := div_le_div_of_nonneg_right ((norm_fst_le (p'-p)).trans (rowMove b wb)) rp.le
        have u : A≤W := by
          unfold W selectedTravelBudget
          change A≤(A+B*K*(P+A))*(1+t)
          nlinarith only [mul_nonneg (mul_nonneg B0 K0) (add_nonneg P0 A0),mul_nonneg A0 t0,
            mul_nonneg (mul_nonneg (mul_nonneg B0 K0) (add_nonneg P0 A0)) t0]
        rw [show A*h*r^2/r=A*H by unfold H; field_simp [rp.ne']] at a
        exact a.trans (mul_le_mul_of_nonneg_right u Hp.le)
      · change |(p'.2-p.2)/r^2|≤W*H
        rw [abs_div,abs_of_nonneg (sq_nonneg r)]
        have e : p'.2-p.2=τ*r^2*∑ i,b i*(parts J (r^2) (r^2*L) (Z i)).2 := by
          simp only [p',stepOutput,Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,add_sub_cancel_left,Vp,vector]
          simp_rw [show ∀ i : Fin n,b i*(r^2*(parts J (r^2) (r^2*L) (Z i)).2)=
            r^2*(b i*(parts J (r^2) (r^2*L) (Z i)).2) by intro i; ring,← Finset.mul_sum]
          ring
        rw [e,abs_mul,abs_mul,atime,abs_of_nonneg (sq_nonneg r)]
        have sum : |∑ i,b i*(parts J (r^2) (r^2*L) (Z i)).2|≤B*C := by
          apply (Finset.abs_sum_le_sum_abs ..).trans
          simp only [abs_mul]
          calc _ ≤ ∑ i, |b i| *C := Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left (slow i) (abs_nonneg _)
               _ ≤ B*C := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wb C0
        apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
        have e := mul_le_mul_of_nonneg_left sum (mul_nonneg hp.le (sq_nonneg r))
        have cap : B*K*(P+A)*(1+t)≤W := by
          unfold W selectedTravelBudget
          change _≤(A+B*K*(P+A))*(1+t)
          nlinarith only [mul_nonneg A0 (show 0≤1+t by positivity)]
        nlinarith only [e,mul_le_mul_of_nonneg_right cap (mul_nonneg Hp.le (sq_nonneg r)),
          show h*r^2*(B*C)=B*K*(P+A)*(1+t)*H*r^2 by dsimp [C,H]; ring]
    rw [dividedStageMove,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Hp]
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by field_simp [Hp.ne'])
  refine ⟨fun i => innerRead w r (Z i),?_,?_,?_,?_⟩
  · intro i
    change innerRead w r (Z i)=stepOutput (T.1 i) (scaledRates J w r L) H x (fun j => innerRead w r (Z j))
    rw [show Z i=stepOutput (T.1 i) Vp τ p Z from stageEq i,scale_row J w rp L h]
  · rw [output,scale_row J w rp L h]
  · intro i
    have e := scaledTravel (T.1 i) (row i)
    rw [← show Z i=stepOutput (T.1 i) Vp τ p Z from stageEq i] at e
    exact e
  · have e := scaledTravel T.2.1 wt
    rw [← output] at e
    exact e

/-- This is the signed component expansion on the very outward
return branch of a PaperStoppedChain. The analytic core only
restricts the state box on which Cauchy is applied; it never
restricts h from below. -/
theorem actual_chain_stage_coefficients_core {ρ Ω : Radii} {G : Set (Data ρ)}
    {n : ℕ} {J : Data ρ} {T : Table n} {U : Uniform} {w : Wing} {φ : ℝ → ℝ}
    {r h L a K B d P S : ℝ} {M : Selection} {k j : ℕ} {z : ℕ → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (hj : J ∈ G)
    (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (dp : 0≤d)
    (small : StepSmall B K h) (da : d≤a/2) (ep : r^2≤a/2) (lp : |r^2*L|≤a/2)
    (region : U.stageRegion=ball 0 d) (ord : orderTwo T)
    (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (wt : ∑ i, |T.2.1 i|≤B)
    (read : ScaledReadingBounds J φ U w a d r L K (scaledReading r (innerHeight M U w r) L))
    (chain : PaperStoppedChain T J U w d r h L 0 M k z) (hj' : j<k)
    (ht : z j ∈ innerInterval U r) (S1 : 1≤S) (BS : B≤S)
    (coeff : ∀ i, |J.1 i|≤S) (tb : |z j|≤S) (lc : |center J|≤S)
    (lb : |L-center J|≤S*r) (th : |Fold.theta J.1 (center J)|≤S)
    (comp : J.1 3+2≠0)
    (beta : |Cubic.beta T-1/12|≤S) (alpha : |2*Cubic.alpha T-1/6|≤S)
    (state : |scaledReading r (innerHeight M U w r) L (z j)-
        (foldParabola (z j)+r*radiusGraphJet J w (z j))|≤S*r^2)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (S*r^2))
    (travel : selectedTravelBudget B K (pointSizeBudget U K)*(1+z j)≤S)
    (core : ‖((z j,scaledReading r (innerHeight M U w r) L (z j)):Plane)‖+
      selectedTravelBudget B K (pointSizeBudget U K)*(1+z j)≤P) :
    let T' := inverseTable (oriented T w)
    let H := h*r
    let V := scaledRates J w r L
    let m := scaledReading r (innerHeight M U w r) L
    let t := z j
    let s := z (j+1)
    let X := (t,m t)
    let Q := (s,m s)
    ∃ Z : Fin n → Plane, Stages T'.1 V H X Z ∧ Q=stepOutput T'.2.1 V H X Z ∧
      |fastStageRemainder T' V H X Q Z-H^3*(outward w*r*fastTrapFirst J T t-
        H*outward w*FoldResidual.gamma T*t/2)|≤actualStageErrorBudget S*H^3*r^2 ∧
      |slowStageRemainder T' V H X Q Z-H^3*(outward w*r*slowTrapFirst J T-
        H*outward w*FoldResidual.gamma T/4)|≤actualStageErrorBudget S*H^3*r^2 ∧
      |(V Q).1-(V X).1-H*(outward w*r*firstFastSlope J/2)|≤actualFastIncrementBudget S*H*r^2 := by
  dsimp only
  let T' := inverseTable (oriented T w)
  let H := h*r
  let V := scaledRates J w r L
  let m := scaledReading r (innerHeight M U w r) L
  let t := z j
  let s := z (j+1)
  let X := (t,m t)
  let Q := (s,m s)
  let W := selectedTravelBudget B K (pointSizeBudget U K)*(1+t)
  have Hp : 0<H := mul_pos small.positive rp
  have Hr : H≤r := by unfold H; nlinarith only [mul_le_mul_of_nonneg_right small.upper rp.le]
  have H1 := Hr.trans r1
  have K0 := zero_le_one.trans box.bound_one
  have P0 : 0≤pointSizeBudget U K := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have W0 : 0≤W := by unfold W selectedTravelBudget physicalTravelBudget; have := ht.1; positivity
  have coord := outward_table ord row inv wt w
  have bc : Cubic.beta T'=Cubic.beta T ∧ Cubic.alpha T'=Cubic.alpha T := by
    cases w
    · exact ⟨(Cubic.inverse_coordinates ord).2.2,(Cubic.inverse_coordinates ord).2.1⟩
    · have o := Cubic.inverse_coordinates ord
      have b := Cubic.inverse_coordinates o.1
      exact ⟨b.2.2.trans o.2.2,b.2.1.trans o.2.1⟩
  have br := (chain.return_branch j hj' _).mpr rfl
  change branch T' (vector J (r^2) (r^2*L)) U.stageRegion (-w.sign) h
    (innerPoint w r (innerHeight M U w r) (t,L)) (innerPoint w r (innerHeight M U w r) (s,L)) at br
  rw [region,show -w.sign=outward w by cases w <;> norm_num [Wing.sign,outward],
    ← chart_reading rp w (innerHeight M U w r) L t,← chart_reading rp w (innerHeight M U w r) L s] at br
  have fast : |(parts J (r^2) (r^2*L) (physicalChart w r X)).1|≤4*r^2 := by
    have e := read.fast t ht
    change (scaledRates J w r L X).1 ∈ Icc (1/16:ℝ) 4 at e
    rw [scaledRates,rateRead_apply,scaledState_apply,physicalRates] at e
    change (parts J (r^2) (r^2*L) (physicalChart w r X)).1/r^2 ∈ Icc (1/16:ℝ) 4 at e
    have pos : 0≤(parts J (r^2) (r^2*L) (physicalChart w r X)).1 := by
      have b := (le_div_iff₀ (sq_pos_of_pos rp)).mp
        ((by norm_num : (0:ℝ)≤1/16).trans e.1)
      simpa only [zero_mul] using b
    rw [abs_of_nonneg pos]
    exact (div_le_iff₀ (sq_pos_of_pos rp)).mp e.2
  have ps := read.size t ht
  rw [scaledState_apply] at ps
  have pRoom : ‖physicalChart w r X‖≤d := (read.room t ht).trans (by linarith)
  obtain ⟨Z,eq,out,mv,mvq⟩ := actual_branch_scaled_sample box hΩ hn hj rp r1 B0 P0 ht.1 small da ep lp
    pRoom ps fast coord.2.1 coord.2.2 br
  simp only [inner_physical w rp] at eq out mv mvq
  have inBox (q : Plane) (move : ‖dividedStageMove H X q‖≤W) : ‖q‖≤P := by
    have b := move
    rw [dividedStageMove,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Hp] at b
    have b' := mul_le_mul_of_nonneg_left b Hp.le
    rw [← mul_assoc,mul_inv_cancel₀ Hp.ne',one_mul] at b'
    exact (norm_le_norm_sub_add q X).trans (by
      have c := mul_le_of_le_one_left W0 H1
      change ‖X‖+W≤P at core
      linarith only [b',c,core])
  have hx : ‖X‖≤P := by change ‖X‖+W≤P at core; linarith only [core,W0]
  have hq : ‖Q‖≤P := inBox Q mvq
  have hz : ∀ i, ‖Z i‖≤P := fun i => inBox _ (mv i)
  have est := actual_fold_sample_coefficients (J := J) (w := w) Hp Hr r1 S1 coeff tb lc lb th comp state jet
    coord.1 (fun i => (coord.2.1 i).trans BS) (coord.2.2.trans BS)
    (by rwa [bc.1]) (by rwa [bc.2]) eq out hx hq hz
    (fun i => (mv i).trans travel) (mvq.trans travel)
  have xcoef : fastTrapFirst J T' t=fastTrapFirst J T t := by unfold fastTrapFirst; rw [bc.1,bc.2]
  have ycoef : slowTrapFirst J T'=slowTrapFirst J T := by unfold slowTrapFirst; rw [bc.1,bc.2]
  rw [xcoef,ycoef,outward_gamma ord w] at est
  refine ⟨Z,eq,out,?_⟩
  dsimp [H,t,s] at est
  simpa only [mul_assoc] using est

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
