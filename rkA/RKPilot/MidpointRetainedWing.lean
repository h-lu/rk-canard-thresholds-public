module
public import RKPilot.MidpointStageGraph

/-! Physical inner heights of the completed midpoint graph and its genuine RK
steps on the retained interval. The phase is the horizontal output of a step. -/
@[expose] public section
namespace RKPilot.SmallStep.MidpointGraph
open Set A06 CoupledTransport
open CommonTarget (source)
noncomputable section

/-- W at the source expressed in terms of the fast deficit e at its midpoint. -/
def sourceExcess (k l H x e : ℝ) := chart H (x+k/2) e - H*l/2 - H^2/16

variable {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
  (force : |l| ≤ (k/2)*(k/32)^2)

def stageValue : ℝ → ℝ := (stage_graph box hk force).choose
def wingExcess (x : ℝ) := sourceExcess k l H x (stageValue box hk force x)

private theorem stage_small {e : ℝ} (hk1 : k ≤ 1) (he : |e| ≤ (k/32)^2) (hk0 : 0 ≤ k) :
    |e| ≤ 1/64 := by
  nlinarith only [he,mul_self_le_mul_self hk0 hk1]

include box hk in
private theorem base_scale {x : ℝ} (hx : x ∈ Icc 0 Z) : H*(x+k/2) ∈ Icc 0 (1/64) := by
  constructor
  · exact mul_nonneg box.step_pos.le (by linarith only [hk,hx.1])
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hx.2,(le_abs_self k).trans box.tilt] : x+k/2 ≤ 1+Z) box.step_pos.le).trans box.small

include box hk in
private theorem chart_factor {x e f : ℝ} (hx : x ∈ Icc 0 Z) (he : |e| ≤ 1/64) (hf : |f| ≤ 1/64) :
    |1+H*(x+k/2)+H^2*(e+f)/4| ≤ 2 := by
  have h2 := mul_self_le_mul_self box.step_pos.le box.step_le
  have sum := (abs_add_le e f).trans (add_le_add he hf)
  have q := mul_le_mul (show H^2 ≤ (1/64:ℝ)^2 by simpa only [sq] using h2) sum
    (abs_nonneg _) (sq_nonneg _)
  rw [abs_le] at sum ⊢
  have p := base_scale box hk hx
  constructor <;> nlinarith only [p.1,p.2,q,
    mul_le_mul_of_nonneg_left (neg_abs_le (e+f)) (sq_nonneg H),
    mul_le_mul_of_nonneg_left (le_abs_self (e+f)) (sq_nonneg H)]

include box hk force in
/-- Distance to the centered implicit-midpoint translate, with the forcing
visible even when it is much smaller than the closed forcing window. -/
theorem centered_estimate {x : ℝ} (hx : x ∈ Icc 0 Z) :
    |wingExcess box hk force x+H^2/16| ≤ 16*|l|/k + H*|l|/2 := by
  let e := stageValue box hk force x
  have bound : |e| ≤ 8*|l|/k := stage_forcing_bound box hk force x
  have tiny : |e| ≤ 1/64 :=
    stage_small ((le_abs_self k).trans box.tilt) ((stage_graph box hk force).choose_spec.1 x) hk.le
  have c := mul_le_mul (chart_factor box hk hx tiny (by norm_num : |(0:ℝ)| ≤ 1/64))
    bound (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have expr : chart H (x+k/2) e = (1+H*(x+k/2)+H^2*(e+0)/4)*e := by unfold chart; ring
  rw [← abs_mul,← expr] at c
  change |chart H (x+k/2) e-H*l/2-H^2/16+H^2/16| ≤ _
  rw [sub_add_cancel]
  apply (abs_sub ..).trans ((add_le_add c le_rfl).trans_eq _)
  rw [abs_div,abs_mul,abs_of_pos box.step_pos,show |(2:ℝ)|=2 by norm_num]
  ring

include box hk force in
/-- The quantitative height and slope in the fixed-W chart, for the selected graph. -/
theorem excess_estimates :
    (∀ x ∈ Icc 0 Z, |wingExcess box hk force x| ≤ 2*(k/32)^2 + H*|l|/2 + H^2/16) ∧
    ∀ x ∈ Icc 0 Z, ∀ y ∈ Icc 0 Z,
      |wingExcess box hk force x-wingExcess box hk force y| ≤
        (2*(k/32)+H*(k/32)^2)*|x-y| := by
  let e := stageValue box hk force
  obtain ⟨bound,lip,_⟩ := (stage_graph box hk force).choose_spec
  change ∀ x, |e x| ≤ (k/32)^2 at bound
  change ∀ x y, |e x-e y| ≤ _ at lip
  have small (x) := stage_small ((le_abs_self k).trans box.tilt) (bound x) hk.le
  constructor
  · intro x hx
    have eq : chart H (x+k/2) (e x) = (1+H*(x+k/2)+H^2*(e x+0)/4)*e x := by unfold chart; ring
    have c := mul_le_mul (chart_factor box hk hx (small x) (by norm_num : |(0:ℝ)| ≤ 1/64))
      (bound x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    rw [← abs_mul,← eq] at c
    change |chart H (x+k/2) (e x)-H*l/2-H^2/16| ≤ _
    apply (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add c le_rfl)) le_rfl) |>.trans_eq
    rw [abs_div,abs_mul,abs_of_pos box.step_pos,abs_of_nonneg (by positivity : 0 ≤ H^2/16)]
    norm_num
  · intro x hx y _
    have eq : wingExcess box hk force x-wingExcess box hk force y =
        (1+H*(x+k/2)+H^2*(e x+e y)/4)*(e x-e y) + H*(e y)*(x-y) := by
      dsimp [wingExcess,sourceExcess,chart,e]; ring
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos box.step_pos,add_mul]
    have term := mul_le_mul (chart_factor box hk hx (small x) (small y)) (lip x y)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    exact add_le_add (by simpa only [mul_assoc] using term)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound y) box.step_pos.le) (abs_nonneg _))

theorem tubeProfile : TubeProfile Z (wingExcess box hk force) := by
  have k1 := (le_abs_self k).trans box.tilt
  have k2 := mul_self_le_mul_self hk.le k1
  have H2 := mul_self_le_mul_self box.step_pos.le box.step_le
  obtain ⟨value,slope⟩ := excess_estimates box hk force
  refine ⟨fun x hx => (value x hx).trans ?_,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  · nlinarith only [k2,H2,box.step_le,mul_le_mul_of_nonneg_left box.parameter box.step_pos.le]
  · have sqb : (k/32)^2 ≤ 1/64 := by nlinarith only [k2]
    have c : 2*(k/32)+H*(k/32)^2 ≤ 1 := by
      linarith only [k1,mul_le_mul_of_nonneg_left sqb box.step_pos.le,box.step_le]
    simpa only [Real.dist_eq,NNReal.coe_one] using (slope x hx y hy).trans
      (mul_le_mul_of_nonneg_right c (abs_nonneg _))

include box in
/-- Read the actual A06-selected stage using its two endpoint charts. This
calculation holds for an individual source before any graph invariance is used. -/
theorem signed_midpoint_step {D x e : ℝ} (mag : |D| = H) (hx : x ∈ Icc 0 Z) (he : |e| ≤ 1/64)
    (hw : |sourceExcess k l D x e| ≤ 1/8) :
    let t := x-D/2+D*e
    step A05.table k l D (source x (A05.graph k (sourceExcess k l D x e) x)) =
      source t (A05.graph k (chart (-D) (t+k/2) e + D*l/2 - D^2/16) t) := by
  let W := sourceExcess k l D x e
  let d := -(D/2)*(1/2-e)
  let S := fun _ : Fin 1 => source (x+d) (A05.graph k e (x+d))
  let p : Params := (-D,x,W)
  have rows : Stages A05.table.1 (A05.field k l) (-D) (base k p) S := by
    intro i
    apply Prod.ext <;> simp [A05.table,A04.midpointTableau,base,p,S,source,d,W,
      sourceExcess,chart,A05.graph,A05.field] <;> ring
  have hd : |d| ≤ 1/4 := by
    have hi := abs_sub (1/2:ℝ) e
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))] at hi
    dsimp [d]
    rw [abs_mul,abs_neg,abs_div,mag,show |(2:ℝ)|=2 by norm_num]
    nlinarith only [mul_le_mul_of_nonneg_left (hi.trans (add_le_add_right he _)) box.step_pos.le,box.step_le]
  have inside : ‖increments k p S‖ ≤ 1 := by
    apply norm_prod_le_iff.mpr
    constructor <;> apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr <;> intro i
    · change |x+d-x| ≤ 1
      linarith only [show |x+d-x| ≤ 1/4 by simpa using hd]
    · change |A05.graph k e (x+d)-A05.graph k W x-(2*x+k)*(x+d-x)| ≤ 1
      rw [show A05.graph k e (x+d)-A05.graph k W x-(2*x+k)*(x+d-x) = d^2+e-W by
        unfold A05.graph; ring]
      have d2 := mul_self_le_mul_self (abs_nonneg d) hd
      rw [← sq,sq_abs] at d2
      have dsq : |d^2| ≤ 1/4*(1/4:ℝ) := by rwa [abs_of_nonneg (sq_nonneg d)]
      exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans
        (add_le_add dsq he)) hw).trans (by norm_num))
  have size := box.size_le ((abs_of_nonneg hx.1).le.trans hx.2)
  have dom : p ∈ domain 1 k := by
    refine ⟨?_,hw.trans_lt (by norm_num)⟩
    change |-D| * 1*(1+|2*x+k|) < 1/16
    dsimp only [A06.size] at size
    rw [abs_neg,abs_of_pos box.step_pos] at size
    rw [abs_neg,mag]; linarith only [size]
  have eq := unique_rows (p := p) zero_le_one box.rows box.parameter dom rows inside
  dsimp only
  rw [step,straighten_graph]
  change stepOutput _ _ _ (base k p) (stages _ k l p) = _
  rw [← eq]
  apply Prod.ext <;> simp [S,stepOutput,A05.table,A04.midpointWeights,base,p,W,
    sourceExcess,source,chart,d,A05.field,A05.graph] <;> ring

theorem retained_step {x : ℝ} (hx : x ∈ Icc 0 Z) :
    let e := stageValue box hk force
    let W := wingExcess box hk force
    let t := x-H/2+H*e x
    (step A05.table k l H (source x (graphHeight k W x))).1 = t ∧
      (t ∈ Icc 0 Z → step A05.table k l H (source x (graphHeight k W x)) = source t (graphHeight k W t)) := by
  let e := stageValue box hk force
  obtain ⟨b,_,law⟩ := (stage_graph box hk force).choose_spec
  have stepEq := signed_midpoint_step box (abs_of_pos box.step_pos) hx (stage_small ((le_abs_self k).trans box.tilt) (b x) hk.le)
    ((tubeProfile box hk force).bound x hx)
  refine ⟨congrArg Prod.fst stepEq,fun ht => ?_⟩
  let t := x-H/2+H*e x
  have agree := law x
  change chart H (damping k Z t) (e t) = chart (-H) (damping k Z t) (e x)+H*l at agree
  rw [damping_on hk ht] at agree
  apply stepEq.trans
  have normal : chart (-H) (t+k/2) (e x)+H*l/2-H^2/16 = sourceExcess k l H t (e t) := by
    unfold sourceExcess
    linarith only [agree]
  exact congrArg (fun w => source t (A05.graph k w t)) normal

theorem inwardInvariant : InwardInvariant A05.table k l H Z (wingExcess box hk force) := by
  unfold InwardInvariant
  intro x hx
  dsimp only
  intro ht
  obtain ⟨base,edge⟩ := retained_step box hk force hx
  have phase := (step_graph_fst A05.table k l H (wingExcess box hk force x) x).symm.trans base
  change graphBase A05.table k l H (wingExcess box hk force) x = _ at phase
  rw [phase] at ht ⊢
  exact congrArg Prod.snd (edge ht)

/-- The contained inverse is also the positive inner step on the zero-step
midpoint branch. The same stage deficit recovers the original source. -/
theorem retained_inverse (x : ℝ) :
    let e := stageValue box hk force
    let W := wingExcess box hk force
    let t := x-H/2+H*e x
    t ∈ Icc 0 Z →
      branch A05.table (A05.field k l) (stageTube k t (W t)) 1 H
        (source t (graphHeight k W t)) (source x (graphHeight k W x)) := by
  let e := stageValue box hk force
  let W := wingExcess box hk force
  let t := x-H/2+H*e x
  dsimp only
  intro ht
  change t ∈ Icc 0 Z at ht
  have law := (stage_graph box hk force).choose_spec.2.2 x
  change chart H (damping k Z t) (e t) = chart (-H) (damping k Z t) (e x)+H*l at law
  rw [damping_on hk (show t ∈ Icc 0 Z from ht)] at law
  have atTarget : sourceExcess k l (-H) t (e x) = W t := by
    dsimp only [sourceExcess,W,wingExcess]
    change _ = chart H (t+k/2) (e t)-H*l/2-H^2/16
    linarith only [law]
  have small := stage_small ((le_abs_self k).trans box.tilt) ((stage_graph box hk force).choose_spec.1 x) hk.le
  have rev := signed_midpoint_step box (x := t) (e := e x) (D := -H) (abs_neg H ▸ abs_of_pos box.step_pos) ht small
    (atTarget ▸ (tubeProfile box hk force).bound t ht)
  have phase : t-(-H)/2+(-H)*e x = x := by dsimp [t]; ring
  dsimp only at rev
  rw [atTarget,phase,neg_neg] at rev
  have output : chart H (x+k/2) (e x)+-H*l/2-(-H)^2/16 = W x := by
    dsimp [W,wingExcess,sourceExcess,e]; ring
  rw [output] at rev
  have hbr := continued_branch A05.table (k := k) (l := l) (d := 1) zero_le_one box.rows box.parameter box.step_pos.le
    (z := t) (W := W t) (fun τ hτ => by
      refine ⟨?_,((tubeProfile box hk force).bound t ht).trans_lt (by norm_num)⟩
      have size := box.size_le ((abs_of_nonneg ht.1).le.trans ht.2)
      dsimp only [A06.size] at size ⊢
      rw [abs_neg,abs_of_pos box.step_pos] at size
      rw [one_mul,abs_of_nonneg hτ.1,mul_one]
      exact (mul_le_mul_of_nonneg_right hτ.2 (by positivity)).trans_lt (by linarith only [size]))
  rw [one_mul] at hbr
  rw [step,straighten_graph,neg_neg] at rev
  exact rev ▸ hbr

/-- At a nonzero forcing the numerical graph cannot be any vertical translate
of the fold parabola. Both test steps have source and target on the retained wing. -/
theorem nonconstant_excess (hl : l ≠ 0) (space : 2*H ≤ Z) :
    ¬ ∃ w : ℝ, ∀ x ∈ Icc 0 Z, wingExcess box hk force x = w := by
  rintro ⟨w,flat⟩
  let e := stageValue box hk force
  let W := wingExcess box hk force
  let t := fun x => x-H/2+H*e x
  obtain ⟨bound,_,law⟩ := (stage_graph box hk force).choose_spec
  have small (x) : |e x| ≤ 1/64 :=
    stage_small ((le_abs_self k).trans box.tilt) (bound x) hk.le
  have relation {x : ℝ} (hx : x ∈ Icc H (2*H)) :
      w = e x-H^2/4*(1/2-e x)^2 ∧ (x+t x+k)*e x = l := by
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp (small x)).1 box.step_pos.le
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp (small x)).2 box.step_pos.le
    have tx : t x ∈ Icc 0 Z := by
      dsimp [t]; constructor <;> linarith only [lo,hi,hx.1,hx.2,box.step_pos,space]
    have source := flat x ⟨box.step_pos.le.trans hx.1,hx.2.trans space⟩
    have target := flat _ tx
    change sourceExcess k l H x (e x) = w at source
    change sourceExcess k l H (t x) (e (t x)) = w at target
    have eq := law x
    change chart H (damping k Z (t x)) (e (t x)) = chart (-H) (damping k Z (t x)) (e x)+H*l at eq
    rw [damping_on hk tx] at eq
    unfold sourceExcess at source target
    rw [eq] at target
    unfold chart at source target
    have diff : H*((x+t x+k)*e x-l) = 0 := by linarith only [source,target]
    constructor
    · dsimp [t] at target
      linarith only [source,target]
    · exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left box.step_pos.ne')
  have a := relation (x := H) ⟨le_rfl,by linarith only [box.step_pos]⟩
  have b := relation (x := 2*H) ⟨by linarith only [box.step_pos],le_rfl⟩
  have eSum := (abs_le.mp (small H)).2
  have eSum' := (abs_le.mp (small (2*H))).2
  have pos : 0 < 1+H^2/4*(1-e H-e (2*H)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (by linarith))
  have diff : (e H-e (2*H))*(1+H^2/4*(1-e H-e (2*H)))=0 := by linarith only [a.1,b.1]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right pos.ne')
  have first := a.2
  have second := b.2
  dsimp [t] at first second
  rw [← same] at second
  have zero := (mul_eq_zero.mp (show H*e H=0 by linarith only [first,second])).resolve_left box.step_pos.ne'
  rw [zero,mul_zero] at first
  exact hl first.symm

end
end RKPilot.SmallStep.MidpointGraph
