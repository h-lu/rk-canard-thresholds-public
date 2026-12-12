module
public import RKPilot.MidpointRetainedWing
public import RKPilot.FoldStageRoom

/-! Identify the constructed wing with the physical collar selected at the
side section. A full arc is prescribed and every contained point is continued
by the original RK branch, up to and including the central section. -/
@[expose] public section
namespace RKPilot.SmallStep.MidpointGraph
open Set A06 Physical CoupledTransport CoupledTransport.SelectedWing ParallelWeightedTransport
open CommonTarget (source)
noncomputable section

/-- Identification of a trace by inward continuation. For an arbitrary target
start at that target, taking full predecessors until the outermost arc is hit. -/
theorem continue_trace {Z H : ℝ} (hZ : 0 ≤ Z) (hH : 0 < H) (T : ℝ → ℝ)
    (cont : ContinuousOn T (Icc 0 Z)) (drop : ∀ x ∈ Icc 0 Z, H/4 ≤ x-T x)
    (P : ℝ → Prop) (trace : ∀ t ∈ Icc (T Z) Z, P t)
    (next : ∀ x ∈ Icc 0 Z, T x ∈ Icc 0 Z → P x → P (T x)) :
    ∀ t ∈ Icc 0 Z, P t := by
  have cover (j : ℕ) : ∀ t ∈ Icc 0 Z, Z-j*(H/4) ≤ t → P t := by
    induction j with
    | zero =>
      intro t ht lower
      simp only [Nat.cast_zero,zero_mul,sub_zero] at lower
      exact trace t ⟨by linarith only [drop Z ⟨hZ,le_rfl⟩,lower,hH],ht.2⟩
    | succ j ih =>
      intro t ht lower
      by_cases ready : T Z ≤ t
      · exact trace t ⟨ready,ht.2⟩
      have ends : t ∈ Icc (T t) (T Z) := ⟨by linarith only [drop t ht,hH],le_of_not_ge ready⟩
      have sub := Icc_subset_Icc ht.1 (le_refl Z)
      obtain ⟨x,hx,eq⟩ := intermediate_value_Icc ht.2 (cont.mono sub) ends
      have mesh := drop x (sub hx)
      rw [Nat.cast_succ] at lower
      exact eq ▸ next x (sub hx) (eq ▸ ht) (ih x (sub hx) (by linarith only [lower,mesh,eq]))
  intro t ht
  obtain ⟨j,hj⟩ := exists_nat_gt ((Z-t)/(H/4))
  have gt := (div_lt_iff₀ (by linarith only [hH] : 0 < H/4)).mp hj
  exact cover j t ht (by linarith)

variable {ρ : Radii} {U : Uniform} {r h c L : ℝ}

/-- The constructed reference covers the physical collar all the way to -2δ.
Only its restriction to [0,δ/r] enters the stopped theorem. -/
abbrev AttractingBox (δ r h c L : ℝ) :=
  Box A05.table (outward .attracting*r*c) (outward .attracting*r*L) (h*r) (2*(δ/r))

variable (b : AttractingBox U.δ r h c L)
  (hk : 0 < outward .attracting*r*c)
  (force : |outward .attracting*r*L| ≤
    (outward .attracting*r*c/2)*(outward .attracting*r*c/32)^2)

include b in
theorem bridge_box (hZ : 0 ≤ U.δ/r) :
    Box A05.table (outward .attracting*r*c) (outward .attracting*r*L) (h*r) (U.δ/r) :=
  { b with radius := hZ, small := (mul_le_mul_of_nonneg_left
      (by linarith : 1+U.δ/r ≤ 1+2*(U.δ/r)) b.step_pos.le).trans b.small }

/-- The physical height, with the original attracting-wing orientation. -/
def physicalHeight (x : ℝ) := r^2 * graphHeight (outward .attracting*r*c)
  (wingExcess b hk force) (x/(outward .attracting*r))

/-- Equality of the incoming physical collar only on the single full step
ending at the image of the side section. No bridge values occur in the trace. -/
def CollarTrace (m : Selection) :=
  let Z := U.δ/r
  let W := wingExcess b hk force
  let inner := graphBase A05.table (outward .attracting*r*c) (outward .attracting*r*L) (h*r) W Z
  ∀ z ∈ Icc inner Z, m.m .attracting (outward .attracting*r*z) L =
    physicalHeight b hk force (outward .attracting*r*z)

private theorem scale_height (hr : 0 < r) (z : ℝ) :
    physicalHeight b hk force (outward .attracting*r*z) =
      r^2*graphHeight (outward .attracting*r*c) (wingExcess b hk force) z := by
  unfold physicalHeight
  rw [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num [outward]) hr.ne')]

include b hk force in
/-- For any manuscript selection with this collar trace, the actual pasted
graph on the bridge is precisely the graph constructed by the transform. -/
theorem selected_eq {m : Selection} {φ : ℝ → ℝ}
    (adm : mapOK U φ (A05.datum ρ c) A05.table r h m)
    (hr : 0 < r) (hδ : 0 < U.δ) (hL : L ∈ Icc U.Llo U.Lhi)
    (space : h*r ≤ (U.δ/r)/4)
    (stages : StageRoom U .attracting r c (wingExcess b hk force))
    (trace : CollarTrace b hk force m) :
    EqOn (excess m U.δ .attracting r c L) (wingExcess b hk force) (Icc 0 (U.δ/r)) := by
  let s := outward .attracting
  let k := s*r*c
  let l := s*r*L
  let H := h*r
  let Z := U.δ/r
  let W := wingExcess b hk force
  let e := stageValue b hk force
  let F := graphBase A05.table k l H W
  have hZ : 0 ≤ Z := (div_pos hδ hr).le
  have sub : Icc 0 Z ⊆ Icc 0 (2*Z) := Icc_subset_Icc le_rfl (by linarith)
  have rateEq (x) (hx : x ∈ Icc 0 Z) : F x = x-H/2+H*e x :=
    (step_graph_fst ..).symm.trans (retained_step b hk force (sub hx)).1
  obtain ⟨height,lip,_⟩ := (stage_graph b hk force).choose_spec
  have reg : LipschitzWith ⟨k/32,by dsimp [k,s]; positivity⟩ e := LipschitzWith.of_dist_le_mul lip
  have cont : ContinuousOn F (Icc 0 Z) := (show Continuous (fun x => x-H/2+H*e x) from
    (continuous_id.sub continuous_const).add (continuous_const.mul reg.continuous)).continuousOn.congr rateEq
  have gap (x) (hx : x ∈ Icc 0 Z) : H/4 ≤ x-F x ∧ x-F x ≤ 3*H/4 := by
    have small := abs_le.mp (stage_small_here x)
    rw [rateEq x hx]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left small.1 b.step_pos.le,
      mul_le_mul_of_nonneg_left small.2 b.step_pos.le,b.step_pos]
  let P := fun z => m.paste U.δ .attracting (s*r*z) L = r^2*graphHeight k W z
  have br (x) (hx : x ∈ Icc 0 Z) : s*r*x ∈ bridge U.δ .attracting := by
    dsimp [s,outward,bridge]
    have upper := (le_div_iff₀ hr).mp hx.2
    have lower := mul_nonneg hr.le hx.1
    constructor <;> linarith only [lower,upper]
  have all := continue_trace hZ b.step_pos F cont (fun x hx => (gap x hx).1) P (fun x hx => by
    have edge := (gap Z ⟨hZ,le_rfl⟩).2
    have entry : 3*Z/4 ≤ x := by linarith only [edge,space,hx.1,b.step_pos]
    have col := collar_mem .attracting hr (show x ∈ Icc 0 Z from ⟨by linarith, hx.2⟩) entry
    dsimp only [P]
    rw [Selection.paste,ite_eq_left col]
    exact (trace x hx).trans (scale_height b hk force hr x)) (fun x hx ht atSource => by
      let input := source x (graphHeight k W x)
      have edge : step A05.table k l H input = source (F x) (graphHeight k W (F x)) :=
        Prod.ext (step_graph_fst ..) (inwardInvariant b hk force x (sub hx) (sub ht))
      have branch0 := (source_certificate (q := .attracting) ρ hr (bridge_box b hZ)
        hx ((tubeProfile b hk force).bound x (sub hx))).1
      change branch _ _ (scale s r '' stageTube k x (straighten k (source x (A05.graph k (W x) x))).2)
        _ h (scale s r input) (scale s r (step A05.table k l H input)) at branch0
      rw [straighten_graph,edge] at branch0
      rw [show -outward .attracting = 1 by norm_num [outward]] at branch0
      obtain ⟨S,continuous,zero,along,out⟩ := branch0
      have sourceEq : scale s r input = source (s*r*x) (m.paste U.δ .attracting (s*r*x) L) :=
        Prod.ext rfl atSource.symm
      have path : branch A05.table (vector (A05.datum ρ c) (r^2) (r^2*L)) U.stageRegion 1 h (scale s r input)
          (scale s r (source (F x) (graphHeight k W (F x)))) := by
        refine ⟨S,continuous,zero,fun τ hτ => ?_,out⟩
        obtain ⟨rows,room,unique⟩ := along τ hτ
        exact ⟨rows,fun j => stages x hx (room j),unique⟩
      rw [sourceEq] at path
      have law := (adm.2 .attracting _ (Or.inr (br x hx)) L hL).2.2.1 _ path
      exact (congrArg Prod.snd (law.2.2 (Or.inr (br _ ht)))).symm)
  intro x hx
  have eq := all x hx
  change m.paste U.δ .attracting (s*r*x) L = _ at eq
  change m.paste U.δ .attracting (s*r*x) L/r^2-A05.graph k 0 x = W x
  rw [eq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  dsimp [graphHeight,A05.graph]; ring
where
  stage_small_here (x : ℝ) : |stageValue b hk force x| ≤ 1/64 := by
    have tilt := mul_self_le_mul_self hk.le ((le_abs_self _).trans b.tilt)
    have bound := (stage_graph b hk force).choose_spec.1 x
    change |stageValue b hk force x| ≤ _ at bound
    nlinarith only [bound,tilt]

/-- The trace identifies the tube of the selection actually named by the rule. -/
theorem selected_profile {m : Selection} {φ : ℝ → ℝ}
    (adm : mapOK U φ (A05.datum ρ c) A05.table r h m)
    (hr : 0 < r) (hδ : 0 < U.δ) (hL : L ∈ Icc U.Llo U.Lhi)
    (space : h*r ≤ (U.δ/r)/4)
    (stages : StageRoom U .attracting r c (wingExcess b hk force))
    (trace : CollarTrace b hk force m) :
    TubeProfile (U.δ/r) (excess m U.δ .attracting r c L) := by
  have same := selected_eq b hk force adm hr hδ hL space stages trace
  have sub : Icc 0 (U.δ/r) ⊆ Icc 0 (2*(U.δ/r)) :=
    Icc_subset_Icc le_rfl (by linarith only [div_pos hδ hr])
  have p := tubeProfile b hk force
  refine ⟨fun x hx => same hx ▸ p.bound x (sub hx), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [same hx,same hy]
  exact p.slope.dist_le_mul x (sub hx) y (sub hy)

end
end RKPilot.SmallStep.MidpointGraph
