module
public import RKPilot.GeneralTableau.MatchedCollarPairedFlow
import all RKPilot.GeneralTableau.MatchedCollarValue

/-! Step-first value compatibility at the retained, fixed physical bridge
sections. The comparison below transports the actual admitted numerical
graph, not the boundary-anchored auxiliary collar of R04. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
  CoupledTransport.SelectedWing OverlapOrbit ActualDetuningReadback EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem scalar_within_quadratic_remainder {g D : ℝ → ℝ} {I : Set ℝ}
    {M x y : ℝ} (conv : Convex ℝ I) (M0 : 0 ≤ M)
    (der : ∀ t ∈ I, HasDerivWithinAt g (D t) I t)
    (lip : ∀ x ∈ I, ∀ y ∈ I, |D y-D x| ≤ M*|y-x|)
    (hx : x ∈ I) (hy : y ∈ I) :
    |g y-g x-D x*(y-x)| ≤ M*|y-x|^2 := by
  let D' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (D t)
  have ll (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) : ‖D' y-D' x‖≤M*‖y-x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [sub_apply]
    simp only [D',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,← mul_sub,Real.norm_eq_abs,abs_mul]
    calc |u| * |D y-D x| ≤ |u| * (M*|y-x|) := mul_le_mul_of_nonneg_left (lip x hx y hy) (abs_nonneg _)
      _ = _ := by ring
  have result := NumericRoot.vector_quadratic_remainder (V := g) (D := D')
    conv M0 (fun t ht => (der t ht).hasFDerivWithinAt) ll hx hy
  simpa only [D',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Real.norm_eq_abs,mul_comm (y-x)] using result

def bridgePairRate (K M : ℝ) : ℝ := (1+M)*K

def bridgePairDefect (Bt K M : ℝ) : ℝ :=
  (1+M)*(2*Bt^2*K^2)+M*(Bt*K)^2

/-- Actual RK step compared to a tangent physical graph at the moving
target abscissa. The constants in this first-order estimate are not
obtained by passing to a reference or a different map. -/
theorem physical_bridge_value_step {n : ℕ} {T : Table n} {V : Plane → Plane}
    {I : Set ℝ} {g D : ℝ → ℝ} {d h Bt K M σ : ℝ}
    (box : AdmissionStageBox T V d h Bt K) (sign : |σ| = 1)
    (weights : ∑ j, T.2.1 j = 1) (M0 : 0 ≤ M)
    (conv : Convex ℝ I)
    (der : ∀ t ∈ I, HasDerivWithinAt g (D t) I t)
    (slope : ∀ t ∈ I, |D t| ≤ M)
    (lip : ∀ x ∈ I, ∀ y ∈ I, |D y-D x| ≤ M*|y-x|)
    (tangent : ∀ x ∈ I, (V (x,g x)).2 = D x*(V (x,g x)).1)
    {p q : Plane} (hx : p.1 ∈ I) (hy : q.1 ∈ I)
    (room : ‖p‖ ≤ d/2) (flowRoom : ‖(p.1,g p.1)‖ ≤ d/2)
    (br : branch T V (ball 0 d) σ h p q) :
    |q.2-g q.1| ≤ (1+bridgePairRate K M*h)*|p.2-g p.1|+
      bridgePairDefect Bt K M*h^2 := by
  let x := p.1
  let y := q.1
  let Q := (x,g x)
  let τ := σ*h
  let B_e := 2*Bt^2*K^2
  have K0 := zero_le_one.trans box.field_bound
  have B0 := zero_le_one.trans box.table_bound
  have hp := box.step_nonneg
  have τabs : |τ|=h := box.time_bound sign
  have τsq : τ^2=h^2 := by rw [← sq_abs,τabs]
  have small : |σ*h| * Bt*K≤1/2 := by rw [show |σ*h|=h from τabs]; exact box.contraction
  have pr : ‖p‖≤d := room.trans (by linarith only [box.radius_pos])
  have fr : ‖Q‖≤d := flowRoom.trans (by linarith only [box.radius_pos])
  have err := continued_endpoint_error br hp box.rows box.weights weights K0 small box.lipschitz
  have err' : ‖q-p-τ • V p‖ ≤ B_e*h^2 := by
    calc _ ≤ 2*Bt^2*K*τ^2*‖V p‖ := err
      _ ≤ 2*Bt^2*K*τ^2*K := mul_le_mul_of_nonneg_left (box.bounded _ pr) (by positivity)
      _ = _ := by rw [τsq]; dsimp [B_e]; ring
  have ex : |y-x-τ*(V p).1| ≤ B_e*h^2 := (norm_fst_le _).trans err'
  have ey : |q.2-p.2-τ*(V p).2| ≤ B_e*h^2 := (norm_snd_le _).trans err'
  have move : |y-x| ≤ h*Bt*K := (norm_fst_le _).trans (box.travel room sign br)
  have taylor : |g y-g x-D x*(y-x)| ≤  M*(Bt*K)^2*h^2 := by
    calc _ ≤ M*|y-x|^2 := scalar_within_quadratic_remainder conv M0 der lip hx hy
      _ ≤ M*(h*Bt*K)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) move 2) M0
      _ = _ := by ring
  have diff : ‖p-Q‖=|p.2-g x| := by
    simp [Q,x,Prod.norm_def,Real.norm_eq_abs]
  have vdiff := (box.lipschitz p Q pr fr)
  rw [diff] at vdiff
  have fast := (norm_fst_le _).trans vdiff
  have slow := (norm_snd_le _).trans vdiff
  have law : (V p).2-D x*(V p).1 =
      ((V p).2-(V Q).2)-D x*((V p).1-(V Q).1) := by
    have e := tangent x hx
    change (V Q).2 = D x*(V Q).1 at e
    rw [e]; ring
  have vel : |(V p).2-D x*(V p).1| ≤ bridgePairRate K M*|p.2-g x| := by
    rw [law]
    calc _ ≤ |(V p).2-(V Q).2|+|D x*((V p).1-(V Q).1)| := abs_sub ..
      _ ≤ K*|p.2-g x|+M*(K*|p.2-g x|) := by
        rw [abs_mul]
        exact add_le_add slow (mul_le_mul (slope x hx) fast (abs_nonneg _) M0)
      _ = _ := by unfold bridgePairRate; ring
  have mulerr : |τ*((V p).2-D x*(V p).1)| ≤ h*(bridgePairRate K M*|p.2-g x|) := by
    rw [abs_mul,τabs]; exact mul_le_mul_of_nonneg_left vel hp
  have slopeErr : |D x*(y-x-τ*(V p).1)| ≤ M*(B_e*h^2) := by
    rw [abs_mul]
    exact mul_le_mul (slope x hx) ex (abs_nonneg _) M0
  have difference : q.2-g y =
      ((p.2-g x)+τ*((V p).2-D x*(V p).1))+
      ((q.2-p.2-τ*(V p).2)-D x*(y-x-τ*(V p).1))-
      (g y-g x-D x*(y-x)) := by ring
  change |q.2-g y| ≤ _
  rw [difference]
  calc _ ≤
      |(p.2-g x)+τ*((V p).2-D x*(V p).1)|+
      |(q.2-p.2-τ*(V p).2)-D x*(y-x-τ*(V p).1)|+
      |g y-g x-D x*(y-x)| := (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (|p.2-g x|+|τ*((V p).2-D x*(V p).1)|)+
        (|q.2-p.2-τ*(V p).2|+|D x*(y-x-τ*(V p).1)|)+
        |g y-g x-D x*(y-x)| :=
          add_le_add (add_le_add (abs_add_le ..) (abs_sub ..)) le_rfl
    _ ≤ (|p.2-g x|+h*(bridgePairRate K M*|p.2-g x|))+
        (B_e*h^2+M*(B_e*h^2))+M*(Bt*K)^2*h^2 :=
          add_le_add (add_le_add (add_le_add le_rfl mulerr) (add_le_add ey slopeErr)) taylor
    _ = _ := by unfold bridgePairDefect; dsimp [B_e,x,y]; ring

private theorem inverseTable_twice {n : ℕ} (T : Table n) :
    inverseTable (inverseTable T)=T := by ext <;> simp [inverseTable]

/-- Exact loss bound for a finite physical bridge chain at the same
fixed radius. The exponential factor is only used for the crude
step-first estimate, and is not a uniform matched-radius claim. -/
def bridgePairBudget (U : Uniform) (r Bt K M B : ℝ) : ℝ :=
  Real.exp (bridgePairRate K M*(U.δ/(U.driftLo*r^2))) *
    (B*r^2+bridgePairDefect Bt K M*(U.δ/(U.driftLo*r^2)))

private theorem finite_bridge_unroll {a b e₀ h c : ℝ} {N : ℕ}
    {err : ℕ → ℝ} (a0 : 0≤a) (b0 : 0≤b) (e00 : 0≤e₀) (hp : 0<h)
    (_c0 : 0≤c) (count : (N:ℝ)*h≤c)
    (seed : err 0 ≤ e₀*h)
    (step : ∀ i<N, err (i+1)≤(1+a*h)*err i+b*h^2) :
    err N≤Real.exp (a*c)*(e₀+b*c)*h := by
  let R := 1+a*h
  have R1 : 1≤R := le_add_of_nonneg_right (mul_nonneg a0 hp.le)
  have R0 : 0≤R := zero_le_one.trans R1
  have byStep : ∀ i ≤ N, err i ≤ R^i*(e₀*h+(i:ℝ)*b*h^2) := by
    intro i hi
    induction i with
    | zero => simpa using seed
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      have recur := step i (Nat.lt_of_succ_le hi)
      change err (i+1)≤R^ (i+1)*(e₀*h+((i+1:ℕ):ℝ)*b*h^2)
      calc err (i+1)≤R*err i+b*h^2 := recur
        _ ≤ R*(R^i*(e₀*h+(i:ℝ)*b*h^2))+b*h^2 :=
          add_le_add (mul_le_mul_of_nonneg_left prev R0) le_rfl
        _ = R^(i+1)*(e₀*h+(i:ℝ)*b*h^2)+b*h^2 := by rw [pow_succ]; ring
        _ ≤ R^(i+1)*(e₀*h+((i+1:ℕ):ℝ)*b*h^2) := by
          have more := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := i+1) R1) (show 0≤b*h^2 by positivity)
          push_cast
          linarith only [more,show (R^(i+1)*(e₀*h+((i:ℝ)+1)*b*h^2))=
            R^(i+1)*(e₀*h+(i:ℝ)*b*h^2)+R^(i+1)*(b*h^2) by ring]
  have expo : R^N≤Real.exp (a*c) := by
    calc R^N≤Real.exp (a*h)^N := pow_le_pow_left₀ R0 (by dsimp [R]; linarith [Real.add_one_le_exp (a*h)]) _
      _ = Real.exp (a*h*(N:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (a*c) := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left count a0,
          show a*h*(N:ℝ)=a*((N:ℝ)*h) by ring])
  have errBudget : e₀*h+(N:ℝ)*b*h^2≤(e₀+b*c)*h := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count b0) hp.le
    nlinarith only [this]
  calc err N≤R^N*(e₀*h+(N:ℝ)*b*h^2) := byStep N le_rfl
    _ ≤ Real.exp (a*c)*((e₀+b*c)*h) := mul_le_mul expo errBudget (by positivity) (Real.exp_pos _).le
    _ = _ := by ring


private theorem pasted_value_on_bridge {U : Uniform} {φ : ℝ → ℝ} {r : ℝ}
    {Z : Selection} (ad : admittedGraphs U φ r Z 4 U.graphBound)
    (w : Wing) {x L : ℝ} (hx : x ∈ bridge U.δ w) (hl : L ∈ Icc U.Llo U.Lhi) :
    Z.paste U.δ w x L = Z.u w x L := by
  classical
  unfold Selection.paste
  split_ifs with hc
  · exact (ad w).1 x ⟨hc,hx⟩ L hl
  · rfl

/-- The forward drift of the admitted map is also the exact inward
radius loss of each oriented arc, including on the inverse wing.
This uses the reverse *continued* branch, not only algebraic stages. -/
private theorem admitted_inward_drift {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {m : Selection} {r h d Bt K L : ℝ}
    (hm : mapOK U φ J T r h m) (region : U.stageRegion = ball 0 d)
    (box : AdmissionStageBox T (vector J (r^2) (r^2*L)) d h Bt K)
    (hl : L ∈ Icc U.Llo U.Lhi) (w : Wing) {p q : Plane}
    (hp : p.1 ∈ collar U.δ w ∪ bridge U.δ w)
    (hq : q.1 ∈ collar U.δ w ∪ bridge U.δ w)
    (readp : p = (p.1,m.paste U.δ w p.1 L))
    (readq : q = (q.1,m.paste U.δ w q.1 L))
    (pr : ‖p‖ ≤ d/2) (qr : ‖q‖ ≤ d/2)
    (edge : branch (oriented T w) (vector J (r^2) (r^2*L)) (ball 0 d) w.sign h p q) :
    U.driftLo*h*r^2 ≤ radius w p-radius w q := by
  rw [radius_sub_sign]
  cases w with
  | attracting =>
    have br : branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h p q := by
      simpa only [region,oriented,Wing.sign] using edge
    have step := (hm.2 .attracting p.1 hp L hl).2.2.1 q (by
      change branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h
        (p.1,m.paste U.δ .attracting p.1 L) q
      rw [← readp]
      exact br)
    simpa [Wing.sign] using step.1
  | repelling =>
    have br := (box.orient Wing.repelling).reverse pr qr (by norm_num [Wing.sign]) edge
    have back : branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h q p := by
      simpa only [region,oriented,Wing.sign,inverseTable_twice,neg_neg] using br
    have step := (hm.2 .repelling q.1 hq L hl).2.2.1 p (by
      change branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h
        (q.1,m.paste U.δ .repelling q.1 L) p
      rw [← readq]
      exact back)
    change U.driftLo*h*r^2 ≤ (-1)*(q.1-p.1)
    linarith only [step.1]

set_option maxHeartbeats 3000000 in
/-- At the fixed physical bridge targets, the same admitted graph is
paired with the tangent flow by following the retained physical RK
chain. The result includes both closed bridge faces. The constant
may deteriorate as r tends to zero. -/
theorem retained_bridge_value_pair {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {r h d A E M W C K Q ℓ B cap P Bt Kf M_g B_pair : ℝ}
    {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane} {a : Wing → ℝ → ℝ}
    {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ} {f m : Selection}
    (valid : U.valid) (rp : 0 < r) (hp : 0 < h) (Bpair0 : 0 ≤ B_pair) (Mg0 : 0 ≤ M_g)
    (region : U.stageRegion = ball 0 d) (graph : U.graphRegion = ball 0 (d/2))
    (hflow : flowOK (bridgeAdmissionGeometry U cap) φ J r f)
    (hmap : mapOK (bridgeAdmissionGeometry U cap) φ J T r h m)
    (ord : orderTwo T)
    (curve : ∀ x, |x| < 3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (w : Wing)
    (seed : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w))
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    (box : AdmissionStageBox T (vector J (r^2) (r^2*L)) d h Bt Kf)
    (read : ∀ i ≤ N w L+1, ∀ t ∈ Icc (3*U.δ/4) (a w L),
      let p := point T J φ w d r h (S w) i (t,L)
      p = (p.1,m.paste U.δ w p.1 L))
    (pair : ∀ x ∈ collar U.δ w, |m.m w x L-f.m w x L| ≤ B_pair*h*r^2)
    (reg : ContDiffOn ℝ 2 (f.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w))
    (slope : ∀ x ∈ collar U.δ w ∪ bridge U.δ w,
      |derivWithin (f.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x| ≤ M_g)
    (lip : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ z ∈ collar U.δ w ∪ bridge U.δ w,
      |derivWithin (f.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) z-
        derivWithin (f.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x| ≤ M_g*|z-x|) :
    ∀ x ∈ bridge U.δ w, |m.u w x L-f.u w x L| ≤ bridgePairBudget U r Bt Kf M_g B_pair*h := by
  classical
  let I := collar U.δ w ∪ bridge U.δ w
  let g := fun x => f.paste U.δ w x L
  let c := U.δ/(U.driftLo*r^2)
  let V := vector J (r^2) (r^2*L)
  have driftp := valid.2.2.2.1
  have c0 : 0 ≤ c := by have := valid.1; dsimp [c]; positivity
  have A0 : 0 ≤ bridgePairRate Kf M_g := by unfold bridgePairRate; have := box.field_bound; positivity
  have B0 : 0 ≤ bridgePairDefect Bt Kf M_g := by unfold bridgePairDefect; positivity
  have conv : Convex ℝ I := by dsimp only [I]; rw [collar_union_bridge_eq_Icc valid.1]; cases w <;> exact convex_Icc ..
  have der : ∀ t ∈ I, HasDerivWithinAt g (derivWithin g I t) I t :=
    fun t ht => (reg.differentiableOn (by decide) t ht).hasDerivWithinAt
  have tang : ∀ t ∈ I, (V (t,g t)).2 = derivWithin g I t*(V (t,g t)).1 := by
    intro t ht
    exact (hflow.2 w t ht L hl).1
  have flowRoom (t : ℝ) (ht : t ∈ I) : ‖((t,g t):Plane)‖ ≤ d/2 :=
    admitted_graph_half_room hflow.1 graph w ht hl
  intro x hx
  have onBridge := (bridge_radius_iff w).mp hx
  have eqm : m.paste U.δ w x L = m.u w x L := pasted_value_on_bridge hmap.1 w hx hl
  have eqf : f.paste U.δ w x L = f.u w x L := pasted_value_on_bridge hflow.1 w hx hl
  by_cases hc : x ∈ collar U.δ w
  · rw [← eqm,← eqf]
    simp only [Selection.paste,ite_eq_left hc]
    refine (pair x hc).trans ?_
    have exp1 : 1 ≤ Real.exp (bridgePairRate Kf M_g*c) :=
      by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg A0 c0)
    have more : B_pair*r^2 ≤ Real.exp (bridgePairRate Kf M_g*c)*
        (B_pair*r^2+bridgePairDefect Bt Kf M_g*c) := by
      calc _ ≤ B_pair*r^2+bridgePairDefect Bt Kf M_g*c := le_add_of_nonneg_right (mul_nonneg B0 c0)
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right exp1 (by positivity : 0≤B_pair*r^2+bridgePairDefect Bt Kf M_g*c)
    calc B_pair*h*r^2 = (B_pair*r^2)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right more hp.le
  have inner : outward w*x < U.δ/2 := by
    have nc := mt (collar_radius_iff w).2 hc
    exact lt_of_not_ge fun le => nc ⟨le,onBridge.2.trans (by linarith only [valid.1])⟩
  obtain ⟨i,hi,t,ht,hit⟩ := seed.read_target valid rp curve hl
    (u := outward w*x) ⟨onBridge.1,by linarith only [inner,(seed.launch L hl).1,valid.1]⟩
  let p := fun j => point T J φ w d r h (S w) j (t,L)
  have xi : (p i).1 = x := by
    change outward w*(p i).1 = outward w*x at hit
    exact mul_left_cancel₀ (by cases w <;> norm_num [outward]) hit
  have brMem (j : ℕ) (hj : j ≤ i) : (p j).1 ∈ bridge U.δ w := by
    rcases eq_or_lt_of_le hj with he | he
    · rw [he,xi]; exact hx
    · exact (bridge_radius_iff w).2
        ⟨(seed.domain L hl j (by omega) t ht).source.1.le, (seed.domain L hl j (by omega) t ht).source.2⟩
  have loc (j : ℕ) (hj : j ≤ i) : (p j).1 ∈ I := Or.inr (brMem j hj)
  have readj (j : ℕ) (hj : j ≤ i) : p j = ((p j).1,m.paste U.δ w (p j).1 L) :=
    read j (hj.trans hi) t ht
  have room (j : ℕ) (hj : j ≤ i) : ‖p j‖ ≤ d/2 := by
    have b := admitted_graph_half_room hmap.1 graph w (loc j hj) hl
    exact (readj j hj).symm ▸ b
  have edge (j : ℕ) (hj : j < i) : branch (oriented T w) V (ball 0 d) w.sign h (p j) (p (j+1)) := by
    rw [← region]
    exact ((seed.family.arc L hl).edge j (by omega) t ht _).mpr rfl
  have drift (j : ℕ) (hj : j < i) : U.driftLo*h*r^2 ≤ radius w (p j)-radius w (p (j+1)) :=
    admitted_inward_drift hmap region box hl w (loc j hj.le) (loc (j+1) (by omega))
      (readj j hj.le) (readj (j+1) (by omega)) (room j hj.le) (room (j+1) (by omega)) (edge j hj)
  have driftSum (j : ℕ) (hj : j ≤ i) : (j:ℝ)*(U.driftLo*h*r^2) ≤ radius w (p 0)-radius w (p j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      linarith only [ih (by omega),drift j (by omega),
        show ((j:ℝ)+1)*(U.driftLo*h*r^2)=(j:ℝ)*(U.driftLo*h*r^2)+U.driftLo*h*r^2 by ring]
  have count : (i:ℝ)*h ≤ c := by
    apply (le_div_iff₀ (by positivity : 0<U.driftLo*r^2)).mpr
    have low := ((bridge_radius_iff w).1 (brMem i le_rfl)).1
    have high := ((bridge_radius_iff w).1 (brMem 0 (Nat.zero_le i))).2
    have tot := driftSum i le_rfl
    dsimp only [OverlapOrbit.radius] at tot
    nlinarith only [tot,low,high]
  have x0 : (p 0).1=outward w*t := rfl
  have col0 : (p 0).1 ∈ collar U.δ w := by
    rw [collar_radius_iff,x0,reflect_radius]
    exact ⟨by linarith only [ht.1,valid.1],by linarith only [ht.2,(seed.launch L hl).2,valid.1]⟩
  let err := fun j => |(p j).2-g (p j).1|
  have init : err 0 ≤ (B_pair*r^2)*h := by
    have e0 := congrArg Prod.snd (readj 0 (Nat.zero_le i))
    change (p 0).2 = m.paste U.δ w (p 0).1 L at e0
    dsimp only [err,g]
    rw [e0]
    simp only [Selection.paste,ite_eq_left col0]
    exact (pair _ col0).trans_eq (by ring)
  have weights : ∑ j, (oriented T w).2.1 j = 1 := by
    cases w <;> exact ord.2.1
  have step (j : ℕ) (hj : j < i) : err (j+1)≤(1+bridgePairRate Kf M_g*h)*err j+bridgePairDefect Bt Kf M_g*h^2 :=
    physical_bridge_value_step (box.orient w) (by cases w <;> norm_num [Wing.sign])
      weights Mg0
      conv der slope lip tang (loc j hj.le) (loc (j+1) (by omega)) (room j hj.le)
      (flowRoom _ (loc j hj.le)) (edge j hj)
  have bound := finite_bridge_unroll A0 B0 (mul_nonneg Bpair0 (sq_nonneg r)) hp c0 count init step
  have val := congrArg Prod.snd (readj i le_rfl)
  change (p i).2=m.paste U.δ w (p i).1 L at val
  dsimp only [err,g] at bound
  rw [val,xi,eqm,eqf] at bound
  exact bound

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
