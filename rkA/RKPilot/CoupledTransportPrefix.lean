module
public import RKPilot.CoupledTransportBounds

/-! Two actual inward steps ending at the section for a coupled, two-stage tableau. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport
open Set A06 ParallelWeightedTransport
open CommonTarget (source)
noncomputable section

namespace TwoStage

abbrev tableau := twoStage (1/12)

/-- The constant comparator translation from the tableau coordinates, evaluated on this tableau. -/
def shift (H : ℝ) := ((Cubic.alpha tableau - Cubic.beta tableau)/2) * H^2

theorem shift_eq (H : ℝ) : shift H = -(H^2)/24 := by
  norm_num [shift, Cubic.alpha, Cubic.beta, tableau, twoStage, Fin.sum_univ_two]
  ring

/-- On the centered field the shifted flow parabola advances by exactly -H/2.
The two unequal stage abscissae are recovered by uniqueness in A06's stage ball. -/
theorem centered_step {k H Z z : ℝ} (b : Box tableau k 0 H Z) (hz : |z| ≤ Z) :
    let S := stages tableau.1 k 0 (-H,z,shift H)
    (S 0).1 = z-H/6 ∧ (S 1).1 = z-H/3 ∧
    step tableau k 0 H (source z (A05.graph k (shift H) z)) =
      source (z-H/2) (A05.graph k (shift H) (z-H/2)) := by
  let X : Blocks 2 := (![-H/6,-H/3], ![5*H^2/72,11*H^2/72])
  have hH := b.step_le
  have hH₂ : H^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self b.step_pos.le hH]
  have hW : |shift H| < 1/4 := by
    rw [shift_eq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg H)]
    norm_num
    linarith
  have hp := b.mem_domain hz hW
  have inside : X ∈ stageBall 2 := by
    apply mem_stageBall.mpr
    apply norm_prod_le_iff.mpr
    constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;> intro i <;>
      fin_cases i <;> norm_num [X,Real.norm_eq_abs,abs_of_pos b.step_pos] <;> nlinarith only [b.step_pos,hH,hH₂,sq_nonneg H]
  have zero (i : Fin 2) : excess (shift H) X i = 0 := by
    fin_cases i <;> simp [excess,X,shift_eq] <;> ring
  have fixed : update tableau.1 k 0 (-H,z,shift H) X = X := by
    ext i <;> fin_cases i <;>
      simp [update,coupling,row_apply,zero,X,tableau,twoStage,Fin.sum_univ_two] <;> ring
  have selected_eq := ((selected_spec zero_le_one b.rows b.parameter hp).2.2 X inside fixed).symm
  have fast : rate tableau k 0 (-H) (z,shift H) = 1/2 := by
    simp only [rate,selected_eq,zero,sub_zero]
    norm_num [tableau,twoStage,Fin.sum_univ_two]
  have inc : meanIncrement tableau k 0 H (z,shift H) = -H/4 := by
    simp only [meanIncrement, selected_eq]
    norm_num [X,tableau,twoStage,Fin.sum_univ_two]
    ring
  refine ⟨?_,?_, Prod.ext ?_ ?_⟩
  · simp [stages,affine,selected_eq,X,sub_eq_add_neg,neg_div]
  · simp [stages,affine,selected_eq,X,sub_eq_add_neg,neg_div]
  · rw [step_graph_fst,projection,fast]
    dsimp [source]
    ring
  · rw [step_graph_snd b,inc]
    dsimp [A05.graph,source]
    ring

/-- Attracting wing s=-1, r=1/128, h=1/16, c=1, L=0 and δ=1/8. -/
abbrev H : ℝ := 1/2048
abbrev k : ℝ := -(1/128)
abbrev advance := step tableau k 0 H

theorem box : Box tableau k 0 H 16 := by
  apply twoStage_box (a := 1/12) (by constructor <;> norm_num) _ (Or.inl rfl) <;> norm_num [k,H]

private theorem stage_bound {x W : ℝ} (hx : |x| ≤ 1) (hW : |W| ≤ 1/8) :
    ‖selected tableau.1 k 0 (-H,x,W)‖ ≤ 1/175 := by
  have hp := box.mem_domain (hx.trans (by norm_num)) (hW.trans_lt (by norm_num))
  have hs := (selected_spec zero_le_one box.rows box.parameter hp).1
  have m := (abs_add_le (2*x) k).trans (add_le_add (show |2*x| ≤ 2 by rw [abs_mul]; norm_num; linarith) le_rfl)
  change ‖selected tableau.1 k 0 (-H,x,W)‖ ≤ size 1 (-H) (2*x+k)*3 at hs
  norm_num [size,H,k] at hs m
  linarith only [hs,m]

private theorem perturbed_speed {x W : ℝ} (hx : |x| ≤ 1) (hW : W ∈ Icc (1/32) (3/32)) :
    rate tableau k 0 (-H) (x,W) < 1/2 := by
  have hw : |W| ≤ 1/8 := abs_le.mpr ⟨by linarith [hW.1],by linarith [hW.2]⟩
  have err := (abs_le.mp (rate_error box (stage_bound hx hw))).2
  linarith only [err,hW.1]

private def outer (x : ℝ) : Plane := source x (A05.graph k (1/16) x)
private def middle (x : ℝ) := advance (outer x)

private theorem step_fst (q : Plane) :
    (advance q).1 = q.1 - H * rate tableau k 0 (-H) (straighten k q) := by
  simpa only [advance, step, physicalRate, Function.comp_apply, neg_mul, sub_eq_add_neg]
    using (physical_abscissa tableau k 0 (-H) q).2

private theorem middle_bounds {x : ℝ} (hx : x ∈ Icc 0 (2*H)) :
    |(middle x).1| ≤ 1 ∧ (straighten k (middle x)).2 ∈ Icc (1/32) (3/32) := by
  have x16 : |x| ≤ 1/16 := abs_le.mpr ⟨by linarith [hx.1],hx.2.trans (by norm_num [H])⟩
  have hs := speed box (x16.trans (by norm_num)) (show |(1:ℝ)/16| ≤ 1/8 by norm_num)
  have eqx := step_graph_fst tableau k 0 H (1/16) x
  change (middle x).1 = x - H * rate tableau k 0 (-H) (x,1/16) at eqx
  have m16 : |(middle x).1| ≤ 1/16 := by
    rw [abs_le]
    dsimp only [H] at eqx hx hs
    constructor <;> linarith only [eqx,hs.1,hs.2,hx.1,hx.2]
  have eqy := step_graph_snd box x (1/16)
  change (middle x).2 = _ at eqy
  have inc := (meanIncrement_le box (x,1/16)).trans
    (stage_bound (x16.trans (by norm_num)) (by norm_num))
  have square {v : ℝ} (h : |v| ≤ 1/16) : v^2 ≤ (1/16)^2 := by
    simpa only [← sq,sq_abs] using mul_self_le_mul_self (abs_nonneg v) h
  refine ⟨m16.trans (by norm_num),?_⟩
  change (middle x).2 - A05.graph k 0 (middle x).1 ∈ _
  rw [eqy]
  dsimp only [A05.graph,k,H]
  constructor <;> linarith only [square x16, square m16, (abs_le.mp x16).1, (abs_le.mp x16).2,
    (abs_le.mp m16).1,(abs_le.mp m16).2,(abs_le.mp inc).1,(abs_le.mp inc).2,
    sq_nonneg x,sq_nonneg (middle x).1]

/-- Shoot two successive genuine RK steps to the prescribed section. The middle height is the
output of the first step and the input to the second. -/
private theorem hit_section : ∃ x ∈ Icc 0 (2*H), (advance (middle x)).1 = 0 := by
  let f := fun x : ℝ => (advance (middle x)).1
  have ends : 0 ≤ 2*H := by norm_num [H]
  have xbound {x : ℝ} (hx : x ∈ Icc 0 (2*H)) : |x| ≤ 16 :=
    abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2, show 2*H ≤ 16 by norm_num [H]]⟩
  have mb {x : ℝ} (hx : x ∈ Icc 0 (2*H)) : |(straighten k (middle x)).2| ≤ 1/8 := by
    obtain ⟨_,lo,hi⟩ := middle_bounds hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have cont : ContinuousOn f (Icc 0 (2*H)) := by
    intro x hx
    have p : (-H,straighten k (outer x)) ∈ domain 1 k := by
      rw [outer,straighten_graph]
      exact box.mem_domain (xbound hx) (by norm_num)
    have q := box.mem_domain ((middle_bounds hx).1.trans (by norm_num : (1:ℝ) ≤ 16))
      ((mb hx).trans_lt (by norm_num : (1:ℝ)/8 < 1/4))
    have o : Continuous outer := by unfold outer source A05.graph; fun_prop
    have m := (step_smooth box p).1.continuousAt.comp o.continuousAt
    exact (((step_smooth box q).1.continuousAt.comp m).fst).continuousWithinAt
  have bracket {x : ℝ} (hx : x ∈ Icc 0 (2*H)) : x-3*H/2 ≤ f x ∧ f x ≤ x-H/2 := by
    have a := speed box (xbound hx) (show |(1:ℝ)/16| ≤ 1/8 by norm_num)
    have c := speed box ((middle_bounds hx).1.trans (by norm_num)) (mb hx)
    have fst := step_fst (outer x)
    rw [outer,straighten_graph] at fst
    change (middle x).1 = x - H*_ at fst
    have snd := step_fst (middle x)
    change f x = _ at snd
    change 1/4 ≤ rate tableau k 0 (-H) (straighten k (middle x)) ∧
      rate tableau k 0 (-H) (straighten k (middle x)) ≤ 3/4 at c
    dsimp only [H] at fst snd a c ⊢
    constructor <;> linarith only [fst,snd,a.1,a.2,c.1,c.2]
  have a := (bracket (left_mem_Icc.mpr ends)).2
  have c := (bracket (right_mem_Icc.mpr ends)).1
  dsimp only [H] at a c
  exact intermediate_value_Icc ends cont (show 0 ∈ Icc (f 0) (f (2*H)) from
    ⟨by linarith only [a],by dsimp only [H]; linarith only [c]⟩)

/-- A supplied numerical edge in the inner strip has a unique explicit centered comparator
source. The numerical source lies strictly between the target and that comparator source. -/
theorem centered_cell {w : ℝ → ℝ} {z ξ : ℕ → ℝ} {i : ℕ} (hz : |z (i+1)| ≤ 1)
    (outward : 0 ≤ z (i+1)) (hw : w (z (i+1)) - A05.graph k 0 (z (i+1)) ∈ Icc (1/32) (3/32))
    (numerical : advance (source (z (i+1)) (w (z (i+1)))) = source (z i) (w (z i)))
    (preimage : ξ (i+1) = z i + H/2) :
    let s := schedule tableau k 0 H w (shift H) z ξ
    s.Cell i ∧ z i < z (i+1) ∧ z (i+1) < ξ (i+1) ∧ 0 < s.gap (i+1) ∧ s.defect i = 0 ∧ s.StepBounds rates i := by
  let W := w (z (i+1)) - A05.graph k 0 (z (i+1))
  have edge : A05.graph k W (z (i+1)) = w (z (i+1)) := by dsimp [W,A05.graph]; ring
  have hv : |W| ≤ 1/8 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have nu := congrArg Prod.fst numerical
  rw [← edge, step_graph_fst] at nu
  change z (i+1) - H * rate tableau k 0 (-H) (z (i+1),W) = z i at nu
  have lo := (speed box (hz.trans (by norm_num)) hv).1
  have hi := perturbed_speed hz hw
  dsimp only [H] at lo nu hi preimage
  have inward : z i < z (i+1) := by linarith only [lo,nu]
  have apart : z (i+1) < ξ (i+1) := by dsimp only [W] at nu; linarith only [hi,nu,preimage]
  have hξ : |ξ (i+1)| ≤ 16 := abs_le.mpr ⟨by linarith [(abs_le.mp hz).1],
    by linarith [(abs_le.mp hz).2,preimage]⟩
  have cmp := (centered_step box hξ).2.2
  rw [show ξ (i+1)-H/2 = z i by linarith only [preimage]] at cmp
  have hu : |shift H| ≤ 1/8 := by norm_num [shift_eq,H]
  have cell := cell_of_step box hξ (hz.trans (by norm_num)) hu hv numerical (congrArg Prod.fst cmp)
  refine ⟨cell,inward,apart,?_,?_,bounds_of_cell box hξ (hz.trans (by norm_num)) outward hu hv cell⟩
  · change 0 < w (z (i+1)) - A05.graph k (shift H) (z (i+1))
    dsimp [A05.graph] at hw ⊢
    rw [shift_eq]
    linarith only [hw.1,sq_nonneg H]
  · exact sub_eq_zero.mpr (congrArg Prod.snd cmp)

/-- The numerical graph records the three heights of a true orbit. Only its nodal values
enter the transport identity. The terminal excess is prescribed before shooting. -/
theorem two_cell_section :
    ∃ (w : ℝ → ℝ) (z ξ : ℕ → ℝ),
      let s := schedule tableau k 0 H w (shift H) z ξ
      z 0 = 0 ∧ z 2 ≤ 2*H ∧ w (z 2) = A05.graph k (1/16) (z 2) ∧
      (∀ i < 2, s.Cell i ∧ z i < z (i+1) ∧ z (i+1) < ξ (i+1) ∧
        0 < s.gap (i+1) ∧ s.defect i = 0 ∧ s.StepBounds rates i) ∧
      0 < s.weight 2 ∧ s.weight 2 ≤ rates.envelope 0 (z 2) ∧
      w 0 - A05.graph k (shift H) 0 = s.factor 0 * s.factor 1 * (1/16 - shift H) := by
  obtain ⟨x,hx,hit⟩ := hit_section
  let m := middle x
  let y := (advance m).2
  obtain ⟨hm,hmW⟩ := middle_bounds hx
  have hmw : |(straighten k m).2| ≤ 1/8 := abs_le.mpr ⟨by linarith [hmW.1],by linarith [hmW.2]⟩
  have sm := (speed box (hm.trans (by norm_num)) hmw).1
  change 1/4 ≤ rate tableau k 0 (-H) (straighten k m) at sm
  have first := step_fst m
  change (advance m).1 = 0 at hit
  rw [hit] at first
  have sx := (speed box (show |x| ≤ 16 from abs_le.mpr ⟨by linarith [hx.1],hx.2.trans
    (by norm_num [H])⟩) (show |(1:ℝ)/16| ≤ 1/8 by norm_num)).1
  have second := step_graph_fst tableau k 0 H (1/16) x
  change m.1 = x - H * rate tableau k 0 (-H) (x,1/16) at second
  dsimp only [H] at sm sx first second
  have mpos : 0 < m.1 := by linarith only [first,sm]
  have mx : m.1 < x := by linarith only [second,sx]
  have xpos := mpos.trans mx
  let slope := (m.2-y)/m.1
  let w := fun t : ℝ => y + t*slope +
    t*(t-m.1)*((outer x).2-y-x*slope)/(x*(x-m.1))
  have w0 : w 0 = y := by simp [w]
  have wm : w m.1 = m.2 := by
    dsimp only [w,slope]
    field_simp [mpos.ne',xpos.ne',(sub_pos.mpr mx).ne']
    ring
  have wx : w x = (outer x).2 := by
    dsimp only [w]
    field_simp [xpos.ne',(sub_pos.mpr mx).ne']
    ring
  let z : ℕ → ℝ
    | 0 => 0
    | 1 => m.1
    | _+2 => x
  let ξ := fun j => z (j-1) + H/2
  let s := schedule tableau k 0 H w (shift H) z ξ
  have cells (i : ℕ) (hi : i < 2) : s.Cell i ∧ z i < z (i+1) ∧ z (i+1) < ξ (i+1) ∧
      0 < s.gap (i+1) ∧ s.defect i = 0 ∧ s.StepBounds rates i := by
    apply centered_cell
    · interval_cases i
      · exact hm
      · exact abs_le.mpr ⟨by linarith [hx.1],hx.2.trans (by norm_num [H])⟩
    · interval_cases i
      · exact mpos.le
      · exact xpos.le
    · interval_cases i
      · change w m.1 - A05.graph k 0 m.1 ∈ _
        rw [wm]
        exact hmW
      · change w x - A05.graph k 0 x ∈ _
        rw [wx]
        dsimp [outer,source,A05.graph]
        constructor <;> linarith
    · interval_cases i
      · change advance (source m.1 (w m.1)) = source 0 (w 0)
        rw [wm,w0]
        exact Prod.ext hit rfl
      · change advance (source x (w x)) = source m.1 (w m.1)
        rw [wm,wx]
        rfl
    · simp [ξ]
  have green := s.finite_green (fun i hi => (cells i hi).1)
  have g₂ : s.gap 2 = 1/16 - shift H := by
    change w x - A05.graph k (shift H) x = _
    rw [wx]
    dsimp [outer,source,A05.graph]
    ring
  have weights := s.weight_le box.step_pos (show s.z 0 = 0 from rfl) (fun i hi => (cells i hi).1)
    (fun i hi => (cells i hi).2.2.2.2.2) (le_refl 2)
  refine ⟨w,z,ξ,rfl,hx.2,wx,cells,weights.1,weights.2,?_⟩
  change s.gap 0 = _
  simpa only [Schedule.weight, Finset.sum_range_succ, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, Finset.sum_empty, Nat.reduceAdd, (cells 0 (by decide)).2.2.2.2.1,
    (cells 1 (by decide)).2.2.2.2.1, g₂, one_mul, mul_zero, add_zero] using green

end TwoStage
end
end RKPilot.SmallStep.CoupledTransport
