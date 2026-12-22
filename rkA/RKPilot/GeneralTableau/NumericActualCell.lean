module
public import RKPilot.GeneralTableau.NumericActualRates
import all RKPilot.GeneralTableau.StageMap

/-! The actual finite-step defect estimate on the physical RK branch.
All stage quantities in this file are the stages of that branch, not
the stages of an auxiliary polynomial vector field. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

theorem scale_physical_increment {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ}
    (rp : 0 < r) (L h : ℝ) (q : Plane) :
    innerRead w r ((outward w*h) • vector J (r^2) (r^2*L) q) =
      (h*r) • scaledRates J w r L (innerRead w r q) := by
  rw [map_smul,innerRead_apply,scaledRates,scaledState_apply,physical_inner w rp,rateRead_apply]
  cases w <;> ext <;> simp [outward,vector,physicalRates] <;> field_simp [rp.ne']

theorem scale_row {n : ℕ} {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ}
    (rp : 0 < r) (L h : ℝ) (p : Plane) (Z : Fin n → Plane) (b : Fin n → ℝ) :
    innerRead w r (stepOutput b (vector J (r^2) (r^2*L)) (outward w*h) p Z) =
      stepOutput b (scaledRates J w r L) (h*r) (innerRead w r p) (fun i => innerRead w r (Z i)) := by
  rw [stepOutput,stepOutput,map_add]
  congr 1
  rw [Finset.smul_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (outward w*h) • b i • vector J (r^2) (r^2*L) (Z i) =
      b i • ((outward w*h) • vector J (r^2) (r^2*L) (Z i)) by rw [smul_smul,smul_smul,mul_comm],
    map_smul,scale_physical_increment J w rp L h]
  rw [smul_smul,smul_smul,mul_comm]

def physicalTravelBudget (B K : ℝ) : ℝ := 2*B*(4+K)

def cellScaleBudget (B K D P : ℝ) : ℝ :=
  1+physicalTravelBudget B K+B*K*(P+physicalTravelBudget B K)+K+D*P

/-- Same-branch trapezoidal defects in both scaled components and
the variation of the scaled fast rate across the actual step. -/
theorem actual_scaled_rk_defect {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}
    {T : Table n} {J : Data ρ} {w : Wing} {r h L a K D B d P z : ℝ} {p q : Plane}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (B0 : 0 ≤ B) (D0 : 0 ≤ D) (P0 : 0 ≤ P) (z0 : 0 ≤ z)
    (small : StepSmall B K h) (da : d ≤ a/2) (ep : r^2 ≤ a/2) (lp : |r^2*L| ≤ a/2)
    (pr : ‖p‖ ≤ d) (qr : ‖q‖ ≤ d)
    (ps : ‖((p,(r^2,r^2*L)):Plane × Plane)‖ ≤ r*(P*(1+z)))
    (fast : |(parts J (r^2) (r^2*L) p).1| ≤ 4*r^2)
    (row : A06.RowBound T.1 B) (ord : orderTwo T) (wt : ∑ i, |T.2.1 i| ≤ B)
    (br : branch T (vector J (r^2) (r^2*L)) (ball 0 d) (outward w) h p q)
    (jets : ScaledFieldJets J w r L a K D) :
    let V := scaledRates J w r L
    let x := innerRead w r p
    let y := innerRead w r q
    let H := h*r
    let U := cellScaleBudget B K D P*(1+z)
    ‖y-x-(H/2) • (V x+V y)‖ ≤ trapezoidBudget B U D*H^3 ∧
      ‖V y-V x‖ ≤ (U^2+D*U^2)*H := by
  let Vp := vector J (r^2) (r^2*L)
  let τ := outward w*h
  let V := scaledRates J w r L
  let x := innerRead w r p
  let y := innerRead w r q
  let H := h*r
  let A := physicalTravelBudget B K
  let U := cellScaleBudget B K D P*(1+z)
  let Jx := scaledColumn J w r (scaledState w r L x)
  have hp := small.positive
  have Hp : 0 ≤ H := by dsimp [H]; positivity
  have H1 : H ≤ 1 := by dsimp [H]; nlinarith only [mul_le_mul small.upper r1 rp.le zero_le_one]
  have h1 := small.upper
  have K0 := zero_le_one.trans box.bound_one
  have ap := box.radius_pos
  have ba : d ≤ a := by linarith
  have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have slice := field_slice hΩ hn box (by norm_num) hj ⟨sq_nonneg r,ν1⟩
    (ep.trans (by linarith)) (lp.trans (by linarith))
  have atime : |τ| = h := by dsimp [τ]; rw [abs_mul,outward_abs,abs_of_pos hp,one_mul]
  obtain ⟨s,_,_,path,out⟩ := br
  let Z := s h
  have stageEq : Stages T.1 Vp τ p Z := (path h ⟨hp.le,le_rfl⟩).1
  have stageRoom (i : Fin n) : ‖Z i‖ ≤ d := (mem_ball_zero_iff.mp ((path h ⟨hp.le,le_rfl⟩).2.1 i)).le
  have output : q = stepOutput T.2.1 Vp τ p Z := out
  have Vsize : ‖Vp p‖ ≤ (4+K)*r^2 := by
    have slow := (norm_snd_le _).trans (box.bounded J hj p (r^2) (r^2*L)
      (coords_le (pr.trans ba) (show |r^2| ≤ a by rw [abs_of_nonneg (sq_nonneg r)]; linarith) (lp.trans (by linarith))))
    change |(parts J (r^2) (r^2*L) p).2| ≤ K at slow
    rw [norm_prod_le_iff]
    refine ⟨fast.trans (by nlinarith only [mul_nonneg K0 (sq_nonneg r)]),?_⟩
    change |r^2*(parts J (r^2) (r^2*L) p).2| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left slow (sq_nonneg r)).trans (by nlinarith only [sq_nonneg r])
  have travel := actual_stage_travel B0 K0 (by rw [atime]; exact small.contraction)
    row stageEq pr stageRoom (fun x y hx hy => slice.lip x y (hx.trans ba) (hy.trans ba))
  have move (i : Fin n) : ‖Z i-p‖ ≤ A*h*r^2 := by
    rw [atime] at travel
    exact ((travel i).trans (mul_le_mul_of_nonneg_left Vsize (by positivity))).trans_eq (by dsimp [A,physicalTravelBudget]; ring)
  have stageSpeed (i : Fin n) : ‖Vp (Z i)‖ ≤ 2*((4+K)*r^2) := by
    have tr := (norm_le_norm_sub_add (Vp (Z i)) (Vp p)).trans
      (add_le_add ((slice.lip _ _ ((stageRoom i).trans ba) (pr.trans ba)).trans
        (mul_le_mul_of_nonneg_left (move i) K0)) Vsize)
    have e := mul_le_mul_of_nonneg_right small.contraction (show 0 ≤ 2*((4+K)*r^2) by positivity)
    dsimp [A,physicalTravelBudget] at tr
    nlinarith only [tr,e]
  have rowMove (b : Fin n → ℝ) (wb : ∑ i, |b i| ≤ B) :
      ‖stepOutput b Vp τ p Z-p‖ ≤ A*h*r^2 := by
    rw [stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,atime]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ wb (by positivity) stageSpeed) hp.le).trans_eq
      (by dsimp [A,physicalTravelBudget]; ring)
  have stageBox (p' : Plane) (p'r : ‖p'‖ ≤ d) :
      ‖((p',(r^2,r^2*L)):Plane × Plane)‖ ≤ a/2 := norm_prod_le_iff.mpr
    ⟨p'r.trans da,norm_prod_le_iff.mpr ⟨by simpa [abs_of_nonneg (sq_nonneg r)] using ep,lp⟩⟩
  have stageSize (i : Fin n) : ‖((Z i,(r^2,r^2*L)):Plane × Plane)‖ ≤ r*((P+A)*(1+z)) := by
    have e := norm_le_norm_sub_add ((Z i,(r^2,r^2*L)):Plane × Plane) (p,(r^2,r^2*L))
    have diff : ‖((Z i,(r^2,r^2*L)):Plane × Plane)-(p,(r^2,r^2*L))‖ = ‖Z i-p‖ := by
      simp
    rw [diff] at e
    have a0 : 0 ≤ A := by dsimp [A,physicalTravelBudget]; positivity
    have b : h*r^2 ≤ r := by nlinarith only [mul_le_mul h1 r1 rp.le zero_le_one,
      mul_le_mul_of_nonneg_left (mul_le_mul h1 r1 rp.le zero_le_one) rp.le]
    have bb := mul_le_mul_of_nonneg_left b a0
    nlinarith only [e,move i,ps,bb,mul_nonneg (mul_nonneg a0 rp.le) z0]
  have slow (i : Fin n) : |(parts J (r^2) (r^2*L) (Z i)).2| ≤ K*(r*((P+A)*(1+z))) :=
    (original_slow_size box hΩ hn hj ((stageBox _ (stageRoom i)).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (stageSize i) K0)
  have scaledTravel (b : Fin n → ℝ) (wb : ∑ i, |b i| ≤ B) :
      ‖innerRead w r (stepOutput b Vp τ p Z)-x‖ ≤ U*H := by
    let p' := stepOutput b Vp τ p Z
    let C := K*(r*((P+A)*(1+z)))
    have c0 : 0 ≤ C := by dsimp [C,A,physicalTravelBudget]; positivity
    have T0 : 0 ≤ A := by dsimp [A,physicalTravelBudget]; positivity
    have U0 : 0 ≤ U := by dsimp [U,cellScaleBudget,physicalTravelBudget]; positivity
    have eq : innerRead w r p'-x = innerRead w r (p'-p) := by rw [map_sub]
    change ‖innerRead w r p'-x‖ ≤ _
    rw [eq,innerRead_apply,norm_prod_le_iff]
    refine ⟨?_,?_⟩
    · change |outward w*(p'.1-p.1)/r| ≤ U*H
      rw [abs_div,abs_of_pos rp,abs_mul,outward_abs,one_mul]
      have e : |p'.1-p.1|/r ≤ A*h*r^2/r := div_le_div_of_nonneg_right ((norm_fst_le (p'-p)).trans (rowMove b wb)) rp.le
      have b : A ≤ U := by
        have e : A ≤ cellScaleBudget B K D P := by
          change A ≤ 1+A+B*K*(P+A)+K+D*P
          nlinarith only [mul_nonneg (mul_nonneg B0 K0) (add_nonneg P0 T0),mul_nonneg D0 P0,K0]
        have c : cellScaleBudget B K D P ≤ U := by
          dsimp [U]; nlinarith only [mul_nonneg (show 0 ≤ cellScaleBudget B K D P by unfold cellScaleBudget physicalTravelBudget; positivity) z0]
        exact e.trans c
      refine e.trans ?_
      have id : A*h*r^2/r = A*H := by dsimp [H]; field_simp [rp.ne']
      rw [id]; exact mul_le_mul_of_nonneg_right b Hp
    · change |(p'.2-p.2)/r^2| ≤ U*H
      rw [abs_div,abs_of_nonneg (sq_nonneg r)]
      have e : p'.2-p.2 = τ*r^2*∑ i, b i*(parts J (r^2) (r^2*L) (Z i)).2 := by
        simp only [p',stepOutput,Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,add_sub_cancel_left,Vp,vector]
        simp_rw [show ∀ i : Fin n, b i*(r^2*(parts J (r^2) (r^2*L) (Z i)).2) =
          r^2*(b i*(parts J (r^2) (r^2*L) (Z i)).2) by intro i; ring,← Finset.mul_sum]
        ring
      rw [e,abs_mul,abs_mul,atime,abs_of_nonneg (sq_nonneg r)]
      have bound : |∑ i, b i*(parts J (r^2) (r^2*L) (Z i)).2| ≤ B*C := by
        calc
          _ ≤ ∑ i, |b i*(parts J (r^2) (r^2*L) (Z i)).2| := Finset.abs_sum_le_sum_abs .. 
          _ ≤ ∑ i, |b i| * C := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (slow i) (abs_nonneg _)
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wb c0
      apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
      have e := mul_le_mul_of_nonneg_left bound (mul_nonneg hp.le (sq_nonneg r))
      have cap : B*K*(P+A)*(1+z) ≤ U := by
        unfold U cellScaleBudget
        have b : B*K*(P+A) ≤ 1+A+B*K*(P+A)+K+D*P := by
          linarith only [T0,K0,mul_nonneg D0 P0]
        exact mul_le_mul_of_nonneg_right b (by positivity)
      nlinarith only [e,mul_le_mul_of_nonneg_right cap (mul_nonneg Hp (sq_nonneg r)),
        show h*r^2*(B*C) = B*K*(P+A)*(1+z)*H*r^2 by dsimp [C,H]; ring]
  let Zs := fun i => innerRead w r (Z i)
  have eqs : Stages T.1 V H x Zs := by
    intro i
    change Zs i = stepOutput (T.1 i) V H x Zs
    dsimp [Zs]
    rw [show Z i = stepOutput (T.1 i) Vp τ p Z from stageEq i,scale_row J w rp L h]
  have outs : y = stepOutput T.2.1 V H x Zs := by
    unfold y
    rw [output,scale_row J w rp L h]
  have scaledMove (i : Fin n) : ‖Zs i-x‖ ≤ U*H := by
    have e := scaledTravel (T.1 i) (row i)
    rw [← show Z i = stepOutput (T.1 i) Vp τ p Z from stageEq i] at e
    exact e
  have scaledOut : ‖y-x‖ ≤ U*H := by
    have e := scaledTravel T.2.1 wt
    rw [← output] at e
    exact e
  have mem (p' : Plane) (p'r : ‖p'‖ ≤ d) : innerRead w r p' ∈ scaledBox w r L a := by
    change ‖scaledState w r L (innerRead w r p')‖ ≤ a/2
    rw [scaledState_apply,physical_inner w rp]
    exact stageBox p' p'r
  have xm := mem p pr
  have ym := mem q qr
  have jx := jets.bound x xm
  have size : ‖scaledState w r L x‖ ≤ r*(P*(1+z)) := by unfold x; rw [scaledState_apply,physical_inner w rp]; exact ps
  have db : ‖Jx‖ ≤ U := by
    refine jx.trans ?_
    have e := (div_le_iff₀ rp).mpr ((mul_le_mul_of_nonneg_left size D0).trans_eq (by ring :
      D*(r*(P*(1+z))) = (D*(P*(1+z)))*r))
    have c : K+D*P ≤ cellScaleBudget B K D P := by
      have a0 : 0 ≤ A := by dsimp [A,physicalTravelBudget]; positivity
      change K+D*P ≤ 1+A+B*K*(P+A)+K+D*P
      linarith only [a0,mul_nonneg (mul_nonneg B0 K0) (add_nonneg P0 a0)]
    have b := mul_le_mul_of_nonneg_right c (show 0 ≤ 1+z by positivity)
    nlinarith only [e,b,mul_nonneg K0 z0]
  have U0 : 0 ≤ U := by dsimp [U,cellScaleBudget,physicalTravelBudget]; positivity
  have taylor := jets.taylor x xm y ym
  have e := rk_trapezoid_defect ord Hp H1 B0 U0 D0 row wt eqs outs db scaledMove scaledOut
    (fun i => jets.taylor x xm (Zs i) (mem _ (stageRoom i))) taylor
  have diff : ‖V y-V x‖ ≤ (U^2+D*U^2)*H := by
    have b := mul_le_mul scaledOut scaledOut (norm_nonneg _) (mul_nonneg U0 Hp)
    have e := (norm_le_norm_add_norm_sub (Jx (y-x)) (V y-V x))
    rw [norm_sub_rev (Jx (y-x))] at e
    have b' := (Jx.le_of_opNorm_le db _).trans (mul_le_mul_of_nonneg_left scaledOut U0)
    have h2 : H^2 ≤ H := by nlinarith only [mul_le_of_le_one_right Hp H1]
    nlinarith only [e,b',taylor,mul_le_mul_of_nonneg_left b D0,mul_le_mul_of_nonneg_left h2 (mul_nonneg D0 (sq_nonneg U))]
  exact ⟨e,diff⟩

end
end RKPilot.SmallStep.CompactFold.NumericRoot
