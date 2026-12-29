module
public import RKPilot.GeneralTableau.DotMatchedTrapPair
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

private theorem variation {F D : ℝ → ℝ} {M : ℝ} (_ts : t ≤ s) (M0 : 0 ≤ M)
    (der : ∀ z ∈ Icc t s, HasDerivWithinAt F (D z) (Icc t s) z)
    (bd : ∀ z ∈ Icc t s, |D z| ≤ M) {x y : ℝ} (hx : x ∈ Icc t s) (hy : y ∈ Icc t s) :
    |F y-F x| ≤ M*(s-t) := by
  have e := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le der
    (fun z hz => show ‖D z‖ ≤ M from bd z hz) hx hy
  have d : |y-x| ≤ s-t := abs_le.mpr
    ⟨by linarith only [hy.1,hx.2],by linarith only [hy.2,hx.1]⟩
  exact e.trans (mul_le_mul_of_nonneg_left d M0)

set_option maxHeartbeats 800000 in
theorem cubic_chord {F p q b d : ℝ → ℝ} {M x : ℝ} (hx : x ∈ Icc t s) (M0 : 0 ≤ M)
    (dF : ∀ z ∈ Icc t s, HasDerivWithinAt F (p z) (Icc t s) z)
    (dp : ∀ z ∈ Icc t s, HasDerivWithinAt p (q z) (Icc t s) z)
    (dq : ∀ z ∈ Icc t s, HasDerivWithinAt q (b z) (Icc t s) z)
    (db : ∀ z ∈ Icc t s, HasDerivWithinAt b (d z) (Icc t s) z)
    (bb : ∀ z ∈ Icc t s, |b z| ≤ M) (bd : ∀ z ∈ Icc t s, |d z| ≤ M) :
    |p s-p t-q x*(s-t)| ≤ M*(s-t)^2 ∧
    |F s-F t-(s-t)/2*(p t+p s)+b x*(s-t)^3/12| ≤ 2*M*(s-t)^4 := by
  have ts := hx.1.trans hx.2
  have ds := sub_nonneg.mpr ts
  have ht := left_mem_Icc.mpr ts
  have hs := right_mem_Icc.mpr ts
  let I := Icc t s
  have line (z : ℝ) : HasDerivAt (fun z => z-t) 1 z := (hasDerivAt_id' z).sub_const t
  constructor
  · let u := fun z => p z-q x*(z-t)
    have du (z) (hz : z ∈ I) : HasDerivWithinAt u (q z-q x) I z := by
      simpa only [mul_one,u] using (dp z hz).fun_sub ((line z).const_mul (q x)).hasDerivWithinAt
    have e := variation ts (mul_nonneg M0 ds) du (fun _ hz => variation ts M0 dq bb hx hz) ht hs
    rw [show u s-u t=p s-p t-q x*(s-t) by unfold u; ring] at e
    exact e.trans_eq (by ring)
  let v := fun z => q z-b x*(z-t)
  have dv (z) (hz : z ∈ I) : HasDerivWithinAt v (b z-b x) I z := by
    simpa only [mul_one,v] using (dq z hz).fun_sub ((line z).const_mul (b x)).hasDerivWithinAt
  have qerr (z) (hz : z ∈ I) : |q z-q t-b x*(z-t)| ≤ M*(s-t)^2 := by
    have e := variation ts (mul_nonneg M0 ds) dv (fun _ ha => variation ts M0 db bd hx ha) ht hz
    rw [show v z-v t=q z-q t-b x*(z-t) by unfold v; ring] at e
    exact e.trans_eq (by ring)
  let u := fun z => p z-q t*(z-t)-b x*(z-t)^2/2
  have du (z) (hz : z ∈ I) : HasDerivWithinAt u (q z-q t-b x*(z-t)) I z := by
    convert ((dp z hz).fun_sub ((line z).const_mul (q t)).hasDerivWithinAt).fun_sub
      ((((line z).pow 2).const_mul (b x)).div_const (2:ℝ)).hasDerivWithinAt using 1
    ring
  have perr (z) (hz : z ∈ I) : |p z-p t-q t*(z-t)-b x*(z-t)^2/2| ≤ M*(s-t)^3 := by
    have e := variation ts (show 0 ≤ M*(s-t)^2 by positivity) du qerr ht hz
    rw [show u z-u t=p z-p t-q t*(z-t)-b x*(z-t)^2/2 by unfold u; ring] at e
    exact e.trans_eq (by ring)
  let y := fun z => F z-p t*(z-t)-q t*(z-t)^2/2-b x*(z-t)^3/6
  have dy (z) (hz : z ∈ I) :
      HasDerivWithinAt y (p z-p t-q t*(z-t)-b x*(z-t)^2/2) I z := by
    convert (((dF z hz).fun_sub ((line z).const_mul (p t)).hasDerivWithinAt).fun_sub
      ((((line z).pow 2).const_mul (q t)).div_const (2:ℝ)).hasDerivWithinAt).fun_sub
      ((((line z).pow 3).const_mul (b x)).div_const (6:ℝ)).hasDerivWithinAt using 1
    ring
  have f := variation ts (show 0 ≤ M*(s-t)^3 by positivity) dy perr ht hs
  rw [show F s-F t-(s-t)/2*(p t+p s)+b x*(s-t)^3/12 =
    y s-y t-(s-t)/2*(p s-p t-q t*(s-t)-b x*(s-t)^2/2) by unfold y; ring]
  refine (abs_sub ..).trans (le_trans (b := M*(s-t)^3*(s-t)+(s-t)/2*(M*(s-t)^3)) (add_le_add f ?_) ?_)
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ (s-t)/2 by positivity)]
    exact mul_le_mul_of_nonneg_left (perr s hs) (show 0 ≤ (s-t)/2 by positivity)
  · nlinarith only [mul_nonneg M0 (show 0 ≤ (s-t)^4 by positivity)]


variable {g : CellScale} {x : ℝ}

structure ScaleRoom (g : CellScale) (U : Uniform) (r : ℝ) : Prop where
  valid : U.valid
  rp : 0 < r
  r1 : r ≤ 1
  fast : U.driftHi ≤ g.M
  inv : (U.driftLo*r^2)⁻¹ ≤ g.M
  jet : U.graphBound/r^2 ≤ g.M

structure CellInterval (g : CellScale) (U : Uniform) (r t s x : ℝ) : Prop
    extends ScaleRoom g U r where
  left : t ∈ Ico 0 U.δ
  right : s ∈ Ico 0 U.δ
  middle : x ∈ Icc t s
  mesh : s-t ∈ Icc (U.driftLo*g.h*r^2) (U.driftHi*g.h*r^2)

theorem ScaleRoom.graph (v : ScaleRoom g U r) : U.graphBound ≤ g.M :=
  (le_div_iff₀ (sq_pos_of_pos v.rp) |>.mpr
    (mul_le_of_le_one_right v.valid.2.2.1.le (pow_le_one₀ v.rp.le v.r1))).trans v.jet

theorem CellInterval.trace_bounds (c : CellInterval g U r t s x)
    (hf : admittedGraphs U (φ J) r f 4 U.graphBound) (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi)
    {z : ℝ} (hz : z ∈ Icc t s) {i : ℕ} (hi : i ≤ 4) :
    |traceJet U f w L i z| ≤ g.M := by
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc c.left.1 c.right.2.le
  refine (traceJet_size hf w hl i hi (sub hz)).trans (le_trans ?_ c.jet)
  exact div_le_div_of_nonneg_left c.valid.2.2.1.le (sq_pos_of_pos c.rp)
    (pow_le_pow_of_le_one c.rp.le c.r1 (by omega))

theorem CellInterval.width (c : CellInterval g U r t s x) : s-t ≤ g.M*g.h :=
  c.mesh.2.trans ((mul_le_of_le_one_right (mul_pos c.valid.2.2.2.2.1 g.pos).le
    (pow_le_one₀ c.rp.le c.r1)).trans (mul_le_mul_of_nonneg_right c.fast g.pos.le))

theorem CellInterval.span (c : CellInterval g U r t s x) :
    0 < s-t ∧ U.driftLo*r^2 ≤ (s-t)/g.h := by
  have lo := c.valid.2.2.2.1
  have rp := c.rp
  have hp := g.pos
  exact ⟨lt_of_lt_of_le (by positivity) c.mesh.1,
    (le_div_iff₀ hp).mpr (by linarith only [c.mesh.1])⟩

theorem CellInterval.center (c : CellInterval g U r t s x) : x ∈ Ico 0 U.δ :=
  ⟨c.left.1.trans c.middle.1,c.middle.2.trans_lt c.right.2⟩

theorem CellInterval.chord (c : CellInterval g U r t s x)
    (hf : admittedGraphs U (φ J) r f 4 U.graphBound) (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) :
    let p := traceSlope U f w L
    let F := traceY f w L
    |p s-p t-traceJet U f w L 2 x*(s-t)| ≤ g.M*(s-t)^2 ∧
    |F s-F t-(s-t)/2*(p t+p s)+traceJet U f w L 3 x*(s-t)^3/12| ≤ 2*g.M*(s-t)^4 := by
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc c.left.1 c.right.2.le
  have der (i) (hi : i < 4) (z) (hz : z ∈ Icc t s) :=
    (traceJet_deriv hf w hl i hi (sub hz)).mono sub
  have e := cubic_chord c.middle g.mp.le (der 0 (by decide)) (der 1 (by decide))
    (der 2 (by decide)) (der 3 (by decide))
    (fun z hz => c.trace_bounds hf w hl hz (by decide))
    (fun z hz => c.trace_bounds hf w hl hz (by decide))
  have zero : traceJet U f w L 0 = traceY f w L := by ext; simp [traceJet,mixed,traceY]
  rw [zero,traceJet_slope c.valid hf w hl (Ico_subset_Icc_self c.left),
    traceJet_slope c.valid hf w hl (Ico_subset_Icc_self c.right)] at e
  exact e



def flowChord (f : Selection) (U : Uniform) (w : Wing) (L t s : ℝ) :=
  traceY f w L s-traceY f w L t-(s-t)/2*(traceSlope U f w L t+traceSlope U f w L s)

theorem CellInterval.flow_pair (c : CellInterval g U r t s x)
    (hf : admittedGraphs U (φ J) r f 4 U.graphBound) (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi)
    {A : ℝ} (move : g.Near 9 ((s-t)/g.h) A) :
    let p := traceSlope U f w L
    g.Near 15 ((p s-p t)/g.h) (traceJet U f w L 2 x*A) ∧
    g.Near 39 (flowChord f U w L t s/g.h^3) ((-1/12)* (traceJet U f w L 3 x*(A*A*A))) := by
  have hp := g.pos
  have mp := g.mp
  have sm := c.width
  have ts := c.span.1.le
  obtain ⟨dp,df⟩ := c.chord hf w hl
  have bd (i) (hi : i ≤ 4) : ‖traceJet U f w L i x‖ ≤ g.M := c.trace_bounds hf w hl c.middle hi
  let p := traceSlope U f w L
  let q := traceJet U f w L 2 x
  let b := traceJet U f w L 3 x
  have e : |(p s-p t)/g.h-q*((s-t)/g.h)| ≤ g.M^3*g.h := by
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact dp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ts sm 2) mp.le).trans_eq (by ring))
  refine ⟨((g.bounded (bd 2 (by decide))).mul move).replace e,?_⟩
  have bnd := (g.unitBound (by norm_num : |(-1/12:ℝ)| ≤ 1)).mul
    ((g.bounded (bd 3 (by decide))).mul ((move.mul move).mul move))
  refine bnd.replace (j := 6) ?_
  rw [Real.norm_eq_abs,show flowChord f U w L t s/g.h^3-
    -1/12*(b*((s-t)/g.h*((s-t)/g.h)*((s-t)/g.h))) =
    (flowChord f U w L t s+b*(s-t)^3/12)/g.h^3 by ring,
    abs_div,abs_of_pos (by positivity : 0 < g.h^3),div_le_iff₀ (by positivity)]
  refine df.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ts sm 4) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right g.two (show 0 ≤ g.M^5*g.h^4 by positivity)]


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
