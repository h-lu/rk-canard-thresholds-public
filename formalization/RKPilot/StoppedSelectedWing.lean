module
public import RKPilot.StoppedFoldComparison

/-! Pull back the incident map and flow graphs of Theorem A separately.
The stopping collar lies in the overlap of the manuscript collar and bridge. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport.SelectedWing
open Set Physical A06 ParallelWeightedTransport
open CommonTarget (source)
noncomputable section

/-- Outward sign in the fold chart. The physical inward time has the opposite sign. -/
def outward : Wing → ℝ | .attracting => -1 | .repelling => 1

def method {n : ℕ} (T : Table n) : Wing → Table n
  | .attracting => T | .repelling => inverseTable T

/-- The very same pasted selection expressed as excess in inner height. -/
def excess (S : Selection) (δ : ℝ) (q : Wing) (r c L z : ℝ) :=
  S.paste δ q (outward q*r*z) L / r^2 - A05.graph (outward q*r*c) 0 z

/-- The flow graph is evaluated before applying the original tableau's height shift. -/
def shifted {n : ℕ} (T : Table n) (f : Selection) (δ : ℝ) (q : Wing) (r h c L z : ℝ) :=
  excess f δ q r c L z + ((Cubic.alpha T-Cubic.beta T)/2)*(h*r)^2

theorem graphHeight_excess (S : Selection) (δ : ℝ) (q : Wing) (r c L z : ℝ) :
    graphHeight (outward q*r*c) (excess S δ q r c L) z = S.paste δ q (outward q*r*z) L/r^2 := by
  unfold graphHeight excess A05.graph
  ring

/-- An extension can use the enhanced flow graph across zero. Only its values on the
retained wing are fixed by the pasted physical selection. -/
theorem comparison_height {n : ℕ} {T : Table n} {f : Selection} {δ r h c L : ℝ} {q : Wing}
    {V : ℝ → ℝ} (agree : EqOn V (shifted T f δ q r h c L) (Icc 0 (δ/r)))
    {z : ℝ} (hz : z ∈ Icc 0 (δ/r)) :
    graphHeight (outward q*r*c) V z = f.paste δ q (outward q*r*z) L/r^2 +
      ((Cubic.alpha T-Cubic.beta T)/2)*(h*r)^2 := by
  unfold graphHeight
  rw [agree hz]
  dsimp [shifted,excess,A05.graph]
  ring

private theorem bridge_mem {δ r z : ℝ} (q : Wing) (hr : 0 < r) (hz : z ∈ Icc 0 (δ/r)) :
    outward q*r*z ∈ bridge δ q := by
  have hi := (le_div_iff₀ hr).mp hz.2
  have lo := mul_nonneg hr.le hz.1
  cases q <;> dsimp [outward,bridge] <;> constructor <;> linarith only [hi,lo]

theorem collar_mem {δ r z : ℝ} (q : Wing) (hr : 0 < r) (hz : z ∈ Icc 0 (δ/r))
    (entry : 3*(δ/r)/4 ≤ z) : outward q*r*z ∈ collar δ q := by
  have hi := (le_div_iff₀ hr).mp hz.2
  have lo := mul_le_mul_of_nonneg_right entry hr.le
  have cancel : δ/r*r = δ := div_mul_cancel₀ _ hr.ne'
  have pos := mul_nonneg hz.1 hr.le
  cases q <;> dsimp [outward,collar] <;> constructor <;> nlinarith only [hi,lo,cancel,pos]

variable {n : ℕ} {ρ : Radii} {T : Table n} {U : Uniform} {r h c L : ℝ} {q : Wing}
variable {W : ℝ → ℝ}

/-- A physical branch and a weighted inverse at every contained graph source.
It applies independently to both inputs of an aligned cell. -/
theorem source_certificate (ρ : Radii) (hr : 0 < r)
    (b : Box T (outward q*r*c) (outward q*r*L) (h*r) (U.δ/r))
    {x : ℝ} (hx : x ∈ Icc 0 (U.δ/r)) {v : ℝ} (hv : |v| ≤ 1/8) :
    PhysicalSource ρ T (outward q) r h c L (source x (A05.graph (outward q*r*c) v x)) := by
  have hh := (mul_pos_iff_of_pos_right hr).mp b.step_pos
  apply physical_source (δ := U.δ) ρ T _ (by cases q <;> simp [outward]) hr hh.le
    b.rows b.tilt b.parameter ((abs_of_nonneg hx.1).le.trans hx.2)
  · simpa only [straighten_graph] using hv
  · have eq : h*r*(1+U.δ/r) = h*(r+U.δ) := by field_simp
    simpa only [one_mul,eq] using b.small

private theorem branch_mono {F : Plane → Plane} {D D' : Set Plane} {d h : ℝ} {p y : Plane}
    (sub : D ⊆ D') (e : branch T F D d h p y) : branch T F D' d h p y := by
  obtain ⟨S,cont,zero,along,out⟩ := e
  refine ⟨S,cont,zero,fun τ hτ => ?_,out⟩
  obtain ⟨rows,inside,uniq⟩ := along τ hτ
  exact ⟨rows,fun i => sub (inside i),uniq⟩

/-- The scale of A06's source tubes must fit the common stage region in mapOK. -/
def StageRoom (U : Uniform) (q : Wing) (r c : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 (U.δ/r), scale (outward q) r '' stageTube (outward q*r*c) x (W x) ⊆ U.stageRegion

/-- Use the appropriate implication of the original mapOK at the scaled RK output. -/
theorem invariant_of_mapOK {S : Selection} {φ : ℝ → ℝ}
    (adm : mapOK U φ (A05.datum ρ c) T r h S) (hr : 0 < r) (hL : L ∈ Icc U.Llo U.Lhi)
    (b : Box (method T q) (outward q*r*c) (outward q*r*L) (h*r) (U.δ/r))
    (w : TubeProfile (U.δ/r) (excess S U.δ q r c L))
    (stages : StageRoom U q r c (excess S U.δ q r c L)) :
    InwardInvariant (method T q) (outward q*r*c) (outward q*r*L) (h*r) (U.δ/r)
      (excess S U.δ q r c L) := by
  dsimp only [InwardInvariant]
  intro x hx ht
  let s := outward q
  let W := excess S U.δ q r c L
  let p := source x (graphHeight (s*r*c) W x)
  let o := step (method T q) (s*r*c) (s*r*L) (h*r) p
  have fst : o.1 = graphBase (method T q) (s*r*c) (s*r*L) (h*r) W x := step_graph_fst ..
  have outbox : o.1 ∈ Icc 0 (U.δ/r) := fst ▸ ht
  have src : scale s r p = source (s*r*x) (S.paste U.δ q (s*r*x) L) := by
    refine Prod.ext ?_ ?_
    · rfl
    change r^2 * graphHeight (outward q*r*c) (excess S U.δ q r c L) x = _
    rw [graphHeight_excess]
    dsimp [source,s]
    field_simp
  have cert := (source_certificate ρ hr b hx (w.bound x hx)).1
  change branch _ _ (scale s r '' stageTube (s*r*c) x
    (straighten (s*r*c) (source x (A05.graph (s*r*c) (W x) x))).2) _ _ (scale s r p) (scale s r o) at cert
  rw [straighten_graph] at cert
  have physical := branch_mono (stages x hx) cert
  rw [src] at physical
  have law := adm.2 q _ (Or.inr (bridge_mem q hr hx)) L hL
  have inside : (scale s r o).1 ∈ collar U.δ q ∪ bridge U.δ q := Or.inr (bridge_mem q hr outbox)
  have eq : scale s r o = source ((scale s r o).1) (S.paste U.δ q (scale s r o).1 L) := by
    cases q with
    | attracting => exact (law.2.2.1 _ (by simpa [s,method,outward,source] using physical)).2.2 inside
    | repelling => exact law.2.2.2 _ (by simpa [s,method,outward,source] using physical) inside
  have snd := congrArg Prod.snd eq
  change r^2*o.2 = S.paste U.δ q (s*r*o.1) L at snd
  change o.2 = graphHeight (outward q*r*c) (excess S U.δ q r c L) _
  rw [graphHeight_excess,← fst]
  apply (eq_div_iff (pow_ne_zero _ hr.ne')).mpr
  linarith only [snd]

/-- A stopped chain on the selection named by mapOK, against the shifted height of a
separately named flow selection. Analytic profile bounds are supplied in inner coordinates. -/
theorem selected_chain {S f : Selection} {φ V : ℝ → ℝ} {I : Set ℝ}
    (adm : mapOK U φ (A05.datum ρ c) T r h S) (hr : 0 < r) (hδ : 0 < U.δ)
    (hL : L ∈ Icc U.Llo U.Lhi)
    (b : Box (method T q) (outward q*r*c) (outward q*r*L) (h*r) (U.δ/r))
    (room : h*r ≤ (U.δ/r)/4)
    (w : TubeProfile (U.δ/r) (excess S U.δ q r c L))
    (stages : StageRoom U q r c (excess S U.δ q r c L))
    (v : ComparisonProfile (U.δ/r) V I)
    (agree : EqOn V (shifted T f U.δ q r h c L) (Icc 0 (U.δ/r))) :
    ∃ (z ξ : ℕ → ℝ) (N : ℕ), ComparedChain (method T q) (outward q*r*c) (outward q*r*L)
      (h*r) (U.δ/r) (3*(U.δ/r)/4) (excess S U.δ q r c L) V z ξ N ∧
      outward q*r*z N ∈ collar U.δ q ∩ bridge U.δ q ∧
      ∀ i < N, graphHeight (outward q*r*c) V (ξ (i+1)) =
        f.paste U.δ q (outward q*r*ξ (i+1)) L/r^2 + ((Cubic.alpha T-Cubic.beta T)/2)*(h*r)^2 := by
  obtain ⟨z,ξ,N,C⟩ := stopped_comparison b w (invariant_of_mapOK adm hr hL b w stages)
    v (by positivity : 0 < 3*(U.δ/r)/4) (by linarith only [room])
  exact ⟨z,ξ,N,C,⟨collar_mem q hr (C.nodes _ le_rfl) C.terminal.1,
    bridge_mem q hr (C.nodes _ le_rfl)⟩,fun i hi => comparison_height agree (C.comparison i hi).1⟩

/-- The value component of (3.14) in inner units at a single physical collar point.
The coefficient is evaluated there before subtracting the comparator translation. -/
private theorem collar_value {m f : Selection} {jet : Graph} {B x : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hx : outward q*r*x ∈ collar U.δ q) (hL : L ∈ Icc U.Llo U.Lhi)
    (jets : jetBounds jet (collar U.δ q) (Icc U.Llo U.Lhi) 3 1 (fun _ => B))
    (error : jetBounds (fun y t => m.m q y t-f.m q y t-h^2*r^4*jet y t)
      (collar U.δ q) (Icc U.Llo U.Lhi) 3 1 (fun _ => B*h^3*r^4)) :
    let a := jet (outward q*r*x) L
    let shift := (Cubic.alpha T-Cubic.beta T)/2
    |a| ≤ B ∧ |(excess m U.δ q r c L x - shifted T f U.δ q r h c L x)/(h*r)^2 -
      (a-shift)| ≤ B*h := by
  have j := ((jets 0 (by decide) 0 (by decide)).2 _ hx _ hL).1
  have e := ((error 0 (by decide) 0 (by decide)).2 _ hx _ hL).1
  dsimp [mixed] at j e
  refine ⟨j,?_⟩
  let y := outward q*r*x
  have eq : (excess m U.δ q r c L x - shifted T f U.δ q r h c L x)/(h*r)^2 -
        (jet y L-(Cubic.alpha T-Cubic.beta T)/2) =
      (m.m q y L-f.m q y L-h^2*r^4*jet y L)/(h^2*r^4) := by
    dsimp [shifted,excess,Selection.paste,y]
    rw [ite_eq_left hx,ite_eq_left hx]
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < h^2*r^4), div_le_iff₀ (by positivity)]
  exact e.trans_eq (by ring)

/-- At the section the scaled comparison reads the two selected bridge values. -/
theorem section_gap {m f : Selection} {V : ℝ → ℝ} {z ξ : ℕ → ℝ} {N : ℕ} (hδ : 0 < U.δ)
    (agree : EqOn V (shifted T f U.δ q r h c L) (Icc 0 (U.δ/r)))
    (C : ComparedChain (method T q) (outward q*r*c) (outward q*r*L) (h*r) (U.δ/r)
      (3*(U.δ/r)/4) (excess m U.δ q r c L) V z ξ N) :
    let s := profileSchedule (method T q) (outward q*r*c) (outward q*r*L) (h*r)
      (excess m U.δ q r c L) V z ξ
    s.gap 0 = (m.u q 0 L-f.u q 0 L)/r^2 - ((Cubic.alpha T-Cubic.beta T)/2)*(h*r)^2 := by
  have outside : 0 ∉ collar U.δ q := by
    cases q <;> simp only [collar,mem_Icc,not_and] <;> intro lo <;> linarith
  have atZero (S : Selection) : S.paste U.δ q (outward q*r*0) L = S.u q 0 L := by
    rw [mul_zero]
    exact ite_eq_right outside
  dsimp only [Schedule.gap,profileSchedule]
  rw [graphHeight_excess,comparison_height agree (C.nodes 0 (Nat.zero_le _)),C.section_node,atZero,atZero]
  ring

/-- Apply one matched rule with its original labels and one uniform collar constant.
All source budgets are still evaluated on the realized chain. -/
theorem matched_stopped {G : Set (Data ρ)} {F : Family} {φ : Data ρ → ℝ → ℝ}
    {r₀ h₀ : ℝ} {p : Rule ρ F} (rule : matched G F U φ r₀ h₀ p) :
    ∃ B > (0:ℝ), ∃ ev > (0:ℝ), ∀ (c : ℝ) (θ : F.Param) (r h L : ℝ) (q : Wing) (I : Set ℝ) (V : ℝ → ℝ),
      let J := A05.datum ρ c
      let T := F.atParam θ
      let f := p.flow J r
      let m := p.map J θ r h
      let W := excess m U.δ q r c L
      let s := outward q
      let H := h*r
      let Z := U.δ/r
      let Cθ := (Cubic.alpha T-Cubic.beta T)/2
      J ∈ G → rect r₀ h₀ r h → 0 < U.δ → L ∈ Icc U.Llo U.Lhi →
      Box (method T q) (s*r*c) (s*r*L) H Z → H ≤ Z/4 →
      TubeProfile Z W → StageRoom U q r c W → ComparisonProfile Z V I →
      EqOn V (shifted T f U.δ q r h c L) (Icc 0 Z) →
      flowOK U (φ J) J r f ∧ enhanced U (φ J) J r B ev f ∧ mapOK U (φ J) J T r h m ∧
      ∃ (z ξ : ℕ → ℝ) (N : ℕ), let S := profileSchedule (method T q) (s*r*c) (s*r*L) H W V z ξ
        let a := p.collarJet J θ r q (s*r*z N) L
        ComparedChain (method T q) (s*r*c) (s*r*L) H Z (3*Z/4) W V z ξ N ∧
        s*r*z N ∈ collar U.δ q ∩ bridge U.δ q ∧
        S.gap 0 = (m.u q 0 L-f.u q 0 L)/r^2-Cθ*H^2 ∧
        (∀ i < N, (S.comparisonInput (i+1)).2 = f.paste U.δ q (s*r*ξ (i+1)) L/r^2+Cθ*H^2) ∧
        |a| ≤ B ∧ |S.gap N/H^2 - (a-Cθ)| ≤ B*h ∧
        ∀ (Q : ℝ → ℝ) (E : ℕ → ℝ),
          (∀ i < N, |S.defect i+s*H^3*Q (ξ (i+1))| ≤ H^3*E i) →
          |(S.w 0-S.e 0)/H^2 + s*H*∑ i ∈ Finset.range N, S.weight i*Q (ξ (i+1))| ≤
            profileRates.envelope 0 (z N)*(B*(1+h)+|Cθ|) +
              H*∑ i ∈ Finset.range N, profileRates.envelope 0 (z i)*E i := by
  obtain ⟨B,hB,ev,hev,allData⟩ := rule
  refine ⟨B,hB,ev,hev,?_⟩
  intro c θ r h L q I V J T f m W s H Z Cθ hJ rh hδ hL b room w stages v agree
  obtain ⟨flow,extended,adm,matchedJets⟩ := allData J hJ θ r h rh
  obtain ⟨z,ξ,N,C,atCollar,sources⟩ := selected_chain adm rh.1.1 hδ hL b room w stages v agree
  let S := profileSchedule (method T q) (s*r*c) (s*r*L) H W V z ξ
  let a := p.collarJet J θ r q (s*r*z N) L
  have eq : S.gap N = W (z N)-V (z N) := by dsimp [S,Schedule.gap,profileSchedule,graphHeight,A05.graph]; ring
  obtain ⟨jets,error⟩ := matchedJets q
  obtain ⟨ha,close⟩ := collar_value (T := T) (c := c) rh.1.1 rh.2.1 atCollar.1 hL jets error
  change |a| ≤ B at ha
  change |(W (z N)-shifted T f U.δ q r h c L (z N))/H^2-(a-Cθ)| ≤ B*h at close
  rw [← agree (C.nodes N le_rfl),← eq] at close
  refine ⟨flow,extended,adm,z,ξ,N,C,atCollar,section_gap hδ agree C,sources,ha,close,?_⟩
  intro Q E localError
  apply S.matched_section_error b.step_pos C.section_node C.cells C.bounds s Q E _ _ localError
  change |S.gap N| ≤ H^2*(B*(1+h)+|Cθ|)
  have pos := sq_pos_of_pos b.step_pos
  have tri := abs_sub_le (S.gap N/H^2) (a-Cθ) 0
  simp only [sub_zero] at tri
  have bound : |S.gap N/H^2| ≤ B*(1+h)+|Cθ| := by linarith only [tri,close,abs_sub a Cθ,ha]
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos] at bound
  simpa only [mul_comm (H^2)] using bound

end
end RKPilot.SmallStep.CoupledTransport.SelectedWing
