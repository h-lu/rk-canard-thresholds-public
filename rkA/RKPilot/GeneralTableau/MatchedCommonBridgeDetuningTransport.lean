module
public import RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonBridgeJointJet
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns

/-! R26. The joint fixed-target detuning column of the retained
numerical graph, on the *same* canonical launch and physical stack.
The coefficient in the recurrence is the actual fixed-target
numerical multiplier. Its loss is weighted by outward distance. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h η K C Csection Cpar Kseed L t : ℝ}
  {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}

-- Physical height column, after removing the inverse-phase motion.
def retainedDetuning (q : Plane→Plane) (b : Plane) : ℝ :=
  let A := fderiv ℝ q b
  (A (0,1)).2-phaseSlope q b*(A (0,1)).1

theorem retained_detuning_chart {q : Plane→Plane} {b : Plane}
    (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b)
    (pos : 0<(fderiv ℝ q b (1,0)).1) :
    retainedDetuning q b=fderiv ℝ g.height (target q b) (0,1) := by
  obtain ⟨s,l⟩ := g.columns reg pos
  unfold retainedDetuning phaseSlope
  rw [←s,l]

theorem launch_physical_detuning {t L : ℝ} (reg : DifferentiableAt ℝ S (base w L t))
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S 0) (t,L))
    (qr : ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S 0) (t,L)) :
    fderiv ℝ g.height (target (phaseImage T (canonicalDatum ρ) φ w d r h S 0) (t,L)) (0,1)=
      r^2*axisPartial (0,1) S (base w L t) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S 0
  let b : Plane := (t,L)
  have fixed (b : Plane) : target q b=b := Prod.ext (radius_base w b.2 b.1) rfl
  have eq : g.height=ᶠ[𝓝 b] fun z=>φ (outward w*z.1)+r^2*S (base w z.2 z.1) := by
    filter_upwards [g.on_image] with z hz
    change g.height (target q z)=_ at hz
    rwa [fixed] at hz
  have dl : HasDerivAt (fun l : ℝ=>(t,l)) ((0,1):Plane) L :=
    (hasDerivAt_const L t).prodMk (hasDerivAt_id' L)
  have db : HasDerivAt (fun l : ℝ=>base w l t) ((0,1):Plane) L :=
    (hasDerivAt_const L (outward w*t)).prodMk (hasDerivAt_id' L)
  have sg := (reg.hasFDerivAt.comp_hasDerivAt L db).const_mul (r^2)
  have rhs : HasDerivAt (fun l=>φ (outward w*t)+r^2*S (base w l t)) (r^2*axisPartial (0,1) S (base w L t)) L :=
    sg.const_add _
  -- The base point of the target chart is literally (t,L).
  have gd : DifferentiableAt ℝ g.height b := fixed b ▸ (g.height_smooth qr).differentiableAt (by decide)
  have dx := gd.hasFDerivAt.comp_hasDerivAt L dl
  have eqL := dl.continuousAt.tendsto.eventually eq
  have e := dx.unique (rhs.congr_of_eventuallyEq eqL)
  change _=_
  rw [fixed]
  exact e

/-- The fixed-target horizontal response, with the two true columns
separated. In physical units the detuning contribution to the base
map is one further third power of r. -/
theorem actual_horizontal_detuning_column {q : Plane→Plane} {b : Plane}
    {F : Plane×ℝ→Plane} (g : TargetChart q b) {Cpar Cdet r h : ℝ}
    (r1 : r≤1) (rp : 0<r) (hp : 0≤h) (Cp : 0≤Cpar) (Dp : 0≤Cdet)
    (v : |(fderiv ℝ F (q b,b.2) ((0,1),0)).1|≤Cpar*h)
    (l : ‖fderiv ℝ F (q b,b.2) (0,1)‖≤Cpar*h*r^4)
    (det : |fderiv ℝ g.height (target q b) (0,1)|≤Cdet*r^3) :
    |horizontalColumn F g (0,1)|≤Cpar*(1+Cdet)*h*r^3 := by
  let A := fderiv ℝ F (q b,b.2)
  let G := fderiv ℝ g.height (target q b)
  have e : (((0,G (0,1)),1):Plane×ℝ)=G (0,1) • (((0,1),0):Plane×ℝ)+(0,1) := by
    ext <;> simp
  unfold horizontalColumn
  change |(A ((0,G (0,1)),1)).1|≤_
  rw [e,map_add,map_smul]
  change |G (0,1)*(A ((0,1),0)).1+(A (0,1)).1|≤_
  have b := abs_add_le (G (0,1)*(A ((0,1),0)).1) (A (0,1)).1
  rw [abs_mul] at b
  have c := mul_le_mul det v (abs_nonneg _) (by positivity : 0≤Cdet*r^3)
  have d := (norm_fst_le (A (0,1))).trans l
  change |(A (0,1)).1|≤_ at d
  have r4 : r^4≤r^3 := by nlinarith only [mul_le_mul_of_nonneg_right r1 (pow_nonneg rp.le 3)]
  have u := mul_le_mul_of_nonneg_left r4 (mul_nonneg Cp hp)
  exact b.trans (by nlinarith only [c,d,u])

/-- All quantities come from the identical retained phase images.
The physical height columns at fixed abscissa have order r³.
The horizontal detuning column is bounded before taking the
inverse base derivative; no x- or L-derivative of N(L) is used. -/
structure RetainedDetuningData (q : ℕ→Plane→Plane) (b : Plane)
    (F : Plane×ℝ→Plane) (j : ℕ) (r h Cμ Cdet Choriz : ℝ) : Prop where
  height : ∀ i≤j, ∀ g : TargetChart (q i) b,
    |fderiv ℝ g.height (target (q i) b) (0,1)|≤Cdet*r^3
  multiplier : ∀ i<j, ∀ k : TargetChart (q (i+1)) b,
    |normalMultiplier F (q i) k|≤1-h*(q i b).1/4+Cμ*h*r^2
  step : ∀ i<j, ∀ (g : TargetChart (q i) b) (k : TargetChart (q (i+1)) b),
    let A := fderiv ℝ F (q i b,b.2)
    let G := fderiv ℝ g.height (target (q i) b)
    let D := fderiv ℝ k.height (target (q (i+1)) b)
    let l := A (0,1)
    D (0,1) = normalMultiplier F (q i) k*G (0,1)+l.2-D (1,0)*l.1
  horizontal : ∀ i<j, ∀ g : TargetChart (q i) b,
    |horizontalColumn F g (0,1)|≤Choriz*h*r^3

def retainedPhysicalSlopeBudget (δ Csection : ℝ) : ℝ := 4*δ+Csection

def retainedDetuningBudget (δ Csection Cpar Kseed : ℝ) : ℝ :=
  144*(Kseed+Cpar*(1+retainedPhysicalSlopeBudget δ Csection))

set_option maxHeartbeats 4000000 in
theorem same_completed_detuning_transport
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (valid : U.valid) (η0 : 0≤η) (Cs0 : 0≤Csection) (Cp : 0≤Cpar) (Ks0 : 0≤Kseed)
    (room : 3*(h*r^2)≤U.δ/8) (small : C*(1+Csection)*r≤1/64) (kr : K*r≤1/128)
    (graph : U.graphRegion=ball 0 (d/2))
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (par : BridgeParameterColumns (ρ:=ρ) T U d r h Cpar)
    (data : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (hl : L∈Icc U.Llo U.Lhi)
    (ht : t∈Icc (3*U.δ/4) (a L))
    (stage : BranchRegular T (canonicalDatum ρ) U w d (r^2) h L)
    (reg : ∀ i≤N L+1, ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (sreg : ContDiff ℝ 2 S)
    (launch : |axisPartial (0,1) S (base w L t)|≤Kseed*r^2) :
    RetainedDetuningData (phaseImage T (canonicalDatum ρ) φ w d r h S) (t,L)
      (cell T (canonicalDatum ρ) w d (r^2) h) (N L+1) r h (C*(1+Csection))
      (retainedDetuningBudget U.δ Csection Cpar Kseed)
      (Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)) := by
  classical
  let J := canonicalDatum ρ
  let j := N L+1
  let b : Plane := (t,L)
  let q := phaseImage T J φ w d r h S
  let F := cell T J w d (r^2) h
  let p := fun i=>arcPoint T J φ w d r h L S i t
  let u := fun i=>(q i b).1
  let z := fun i=>u i/r
  let m := fun i=>phaseMultiplier F (q i) (q (i+1)) b
  let v := fun i=>retainedDetuning (q i) b/r^2
  let Q := retainedPhysicalSlopeBudget U.δ Csection
  let M := Kseed+Cpar*(1+Q)
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have δp := valid.1
  have Q0 : 0≤Q := by unfold Q retainedPhysicalSlopeBudget; positivity
  have M0 : 0≤M := by unfold M; positivity
  have arc := data.arcs L hl
  have len : 3*U.δ/4<a L := by linarith only [arc.range.1,mul_pos hp νp]
  obtain ⟨k,life,keep⟩ := arc.retained t ht
  have u0 : u 0=t := radius_base w L t
  have pos (i : ℕ) (hi : i<j) : 0<u i := arc.arc.positive i (by dsimp [j] at hi; omega) t ht
  have drift (i : ℕ) (hi : i<j) : z i-z (i+1)∈Icc (h*r/8) (3*(h*r)) :=
    (keep.edge i (by dsimp [j] at hi; omega)).2
  have upper (i : ℕ) (hi : i≤j) : u i<U.δ := by
    induction i with
    | zero => rw [u0]; linarith only [ht.2,arc.range.2,room,δp]
    | succ i ih =>
      have prev := ih (by omega)
      have d := (drift i (by omega)).1
      change h*r/8≤u i/r-u (i+1)/r at d
      rw [←sub_div,le_div_iff₀ rp] at d
      nlinarith only [prev,d,mul_pos hp νp]
  have floor (i : ℕ) (hi : i≤j) : -3≤z i := by
    by_cases e : i<j
    · exact le_trans (by norm_num) (div_nonneg (pos i e).le rp.le)
    · have eq : i=j := by omega
      have d := (drift (N L) (by dsimp [j]; omega)).2
      have up : 0<z (N L) := div_pos (pos (N L) (by dsimp [j]; omega)) rp
      have hr : h*r≤1 := (mul_le_of_le_one_left rp.le h1).trans r1
      rw [eq]
      change -(3:ℝ)≤z (N L+1)
      linarith only [d,up,hr]
  have absu (i : ℕ) (hi : i≤j) : |u i|≤2*U.δ := by
    apply abs_le.mpr
    refine ⟨?_,(upper i hi).le.trans (by linarith)⟩
    by_cases e : i<j
    · linarith only [pos i e,δp]
    · have eq : i=j := by omega
      have d := (drift (N L) (by dsimp [j]; omega)).2
      change u (N L)/r-u (N L+1)/r≤3*(h*r) at d
      rw [←sub_div,div_le_iff₀ rp] at d
      rw [eq]
      change -(2*U.δ)≤u (N L+1)
      nlinarith only [d,pos (N L) (by dsimp [j]; omega),room,δp]
  have cr (i : ℕ) (hi : i≤j) : HasDerivAt φ (2*(outward w*u i)) (outward w*u i) := by
    have ab : |outward w*u i|≤2*U.δ := by cases w <;> simpa [outward] using absu i hi
    have near : φ=ᶠ[𝓝 (outward w*u i)] fun x=>x^2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |outward w*u i|<3*U.δ by linarith only [ab,δp])] with x hx using curve x hx.le
    simpa using ((hasDerivAt_id (outward w*u i)).pow 2 |>.congr_of_eventuallyEq near)
  have source_room (i : ℕ) (hi : i<j) : ‖q i b‖<d/2 := by
    have eq := same_completed_glued_point rp hp δp η0 room arc data.collarLaw hl (i:=i) (by omega) ht
    have x : outward w*u i∈bridge U.δ w := by
      cases w <;> simp only [bridge,mem_Icc,outward,one_mul,neg_one_mul] <;>
        constructor <;> linarith only [pos i hi,upper i (by omega)]
    have reach := data.room (outward w*u i) (Or.inr x) L hl
    have flip : outward w*(outward w*u i)=u i := by cases w <;> simp [outward]
    have equal : p i=(outward w*u i,sameGluedGraph (ρ:=ρ) T φ U w d r h S a N (outward w*u i) L) := by
      unfold sameGluedGraph
      rw [flip]
      exact eq
    rw [←equal,graph,mem_ball_zero_iff] at reach
    change ‖frame w (p i)‖<d/2
    rw [frame_norm_single]
    exact reach
  have rf (i : ℕ) (hi : i<j) : ContDiffAt ℝ 2 F (q i b,L) :=
    cell_smooth (stage _ _ ((arc.arc.edge i (by dsimp [j] at hi; omega) t ht _).mpr rfl)).2
  have positive (i : ℕ) (hi : i≤j) : 0<(fderiv ℝ (q i) b (1,0)).1 :=
    projection_positive arc.arc hi ht (reg i hi)
  have chart (i : ℕ) (hi : i≤j) : Nonempty (TargetChart (q i) b) := target_chart (reg i hi) (positive i hi)
  have identity (i : ℕ) (hi : i≤j) (g : TargetChart (q i) b) :
      retainedDetuning (q i) b=fderiv ℝ g.height (target (q i) b) (0,1) :=
    retained_detuning_chart g (reg i hi) (positive i hi)
  have physicalSlope (i : ℕ) (hi : i≤j) (g : TargetChart (q i) b) :
      |fderiv ℝ g.height (target (q i) b) (1,0)|≤Q := by
    let D := fderiv ℝ g.height (target (q i) b)
    have hcr : DifferentiableAt ℝ φ (p i).1 := by
      have eq : outward w*u i=(p i).1 := signed_distance w (p i)
      rw [←eq]; exact (cr i hi).differentiableAt
    have bs := dividedSlope_bound rp len ht arc.arc hi g (reg i hi) hcr
    unfold dividedSlope at bs
    rw [(cr i hi).deriv,abs_div,abs_of_pos νp,div_le_iff₀ νp] at bs
    change |D (1,0)-2*(outward w*u i)*outward w|≤Csection*r^2 at bs
    have sg : |outward w|=1 := by cases w <;> norm_num [outward]
    have val : |2*(outward w*u i)*outward w|=2*|u i| := by
      rw [abs_mul,abs_mul,abs_mul,sg,one_mul,mul_one,show |(2:ℝ)|=2 by norm_num]
    have tri := abs_sub_le (D (1,0)) (2*(outward w*u i)*outward w) 0
    rw [sub_zero,sub_zero,val] at tri
    unfold Q retainedPhysicalSlopeBudget
    linarith only [tri,bs,absu i hi,mul_le_of_le_one_right Cs0 ν1]
  have jets (i : ℕ) (hi : i<j) :
      CellJet (image T J φ w d (r^2) h L)
        ((q i b).1,((q i b).2-φ (outward w*(q i b).1))/r^2) r h C := by
    have xpos : outward w*u i=(p i).1 := signed_distance w (p i)
    apply arc.jets ((q i b).1,((q i b).2-φ (outward w*(q i b).1))/r^2) ⟨pos i hi,upper i (by omega)⟩
    change |((p i).2-φ (outward w*u i))/r^2-collarGamma J φ (base w L (u i))|≤_
    rw [show base w L (u i)=((p i).1,L) from Prod.ext xpos rfl,xpos]
    have e := (keep.height i (by dsimp [j] at hi; omega)).trans (min_le_right ..)
    exact le_min (e.trans kr) e
  have multiplier (i : ℕ) (hi : i<j) (k : TargetChart (q (i+1)) b) :
      |normalMultiplier F (q i) k|≤1-h*u i/4+C*(1+Csection)*h*r^2 := by
    have hcr : DifferentiableAt ℝ φ (p (i+1)).1 := by
      rw [←show outward w*u (i+1)=(p (i+1)).1 from signed_distance w (p (i+1))]
      exact (cr (i+1) (by omega)).differentiableAt
    have slope := dividedSlope_bound rp len ht arc.arc (show i+1≤j by omega) k (reg _ (by omega)) hcr
    exact multiplier_bound rp k (image_succ i b) ((rf i hi).differentiableAt (by decide))
      (cr (i+1) (by omega)).differentiableAt (jets i hi) slope
  have trans (i : ℕ) (hi : i<j) (g : TargetChart (q i) b) (k : TargetChart (q (i+1)) b) :
      let A := fderiv ℝ F (q i b,b.2)
      let G := fderiv ℝ g.height (target (q i) b)
      let D := fderiv ℝ k.height (target (q (i+1)) b)
      D (0,1)=normalMultiplier F (q i) k*G (0,1)+(A (0,1)).2-D (1,0)*(A (0,1)).1 :=
    fixed_target_step g k (image_succ i) (reg i (by omega)) (reg (i+1) (by omega)) (rf i hi)
  have columns (i : ℕ) (hi : i<j) :=
    par w L hl (q i b) (source_room i hi) ((rf i hi).differentiableAt (by decide))
  have seed : |v 0|≤16*(M*r) := by
    obtain ⟨g⟩ := chart 0 (Nat.zero_le j)
    have e := launch_physical_detuning (sreg.differentiable (by decide) _) g (reg 0 (Nat.zero_le j))
    unfold v
    rw [identity 0 (Nat.zero_le j) g,e,abs_div,abs_mul,abs_of_pos νp]
    rw [mul_div_cancel_left₀ _ νp.ne']
    have a : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
    unfold M
    nlinarith only [launch,mul_le_mul_of_nonneg_left a Ks0,mul_nonneg Cp (show 0≤1+Q by linarith),
      mul_nonneg (mul_nonneg Cp (show 0≤1+Q by linarith)) rp.le,mul_nonneg Ks0 rp.le]
  have step (i : ℕ) (hi : i<j) :
      0≤z i ∧ h*r/8≤z i-z (i+1) ∧
      |m i|≤1-(h*r)*z i/4+(h*r)/64 ∧
      |v (i+1)-m i*v i|≤M*r*((h*r)*(1+z i)) := by
    obtain ⟨g⟩ := chart i (by omega)
    obtain ⟨k⟩ := chart (i+1) hi
    have me : m i=normalMultiplier F (q i) k := phaseMultiplier_eq F k (reg _ hi) (positive _ hi)
    have d := multiplier i hi k
    have α : C*(1+Csection)*h*r^2≤h*r/64 := by
      nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg hp.le rp.le)]
    have xy : (h*r)*z i=h*u i := by unfold z; field_simp
    refine ⟨(div_pos (pos i hi) rp).le,(drift i hi).1,by rw [me,xy]; linarith only [d,α],?_⟩
    let A := fderiv ℝ F (q i b,b.2)
    let D := fderiv ℝ k.height (target (q (i+1)) b)
    have law := trans i hi g k
    dsimp only at law
    have law' : retainedDetuning (q (i+1)) b-m i*retainedDetuning (q i) b=
        (A (0,1)).2-D (1,0)*(A (0,1)).1 := by
      rw [identity (i+1) hi k,identity i (by omega) g,me]
      dsimp only [A,D]
      linarith only [law]
    have vEq : v (i+1)-m i*v i=((A (0,1)).2-D (1,0)*(A (0,1)).1)/r^2 := by
      unfold v
      rw [←mul_div_assoc,←sub_div,law']
    have col := (columns i hi).1
    change ‖A (0,1)‖≤_ at col
    have x := (norm_fst_le (A (0,1))).trans col
    have y := (norm_snd_le (A (0,1))).trans col
    change |(A (0,1)).1|≤_ at x
    change |(A (0,1)).2|≤_ at y
    have tri := abs_sub (A (0,1)).2 (D (1,0)*(A (0,1)).1)
    rw [abs_mul] at tri
    have sb := mul_le_mul (physicalSlope (i+1) hi k) x (abs_nonneg _) Q0
    have bound : |(A (0,1)).2-D (1,0)*(A (0,1)).1|≤Cpar*(1+Q)*h*r^4 := by
      dsimp only [D] at tri ⊢
      nlinarith only [tri,y,sb]
    rw [vEq,abs_div,abs_of_pos νp,div_le_iff₀ νp]
    apply bound.trans
    have z0 : 0≤z i := (div_pos (pos i hi) rp).le
    have a : Cpar*(1+Q)≤M := by unfold M; linarith
    have b := mul_le_mul_of_nonneg_right a (show 0≤h*r^4 by positivity)
    have c := mul_nonneg (show 0≤M*h*r^4 by positivity) z0
    nlinarith only [b,c]
  have bd (i : ℕ) (hi : i≤j) : |v i|≤144*(M*r) :=
    transport_bound (H:=h*r) (z:=z) (m:=m) (v:=v) (b:=i) (K:=M)
      (mul_nonneg hp.le rp.le) (mul_nonneg M0 rp.le) (floor i hi) seed (fun k hk=>step k (by omega))
  have height (i : ℕ) (hi : i≤j) (g : TargetChart (q i) b) :
      |fderiv ℝ g.height (target (q i) b) (0,1)|≤retainedDetuningBudget U.δ Csection Cpar Kseed*r^3 := by
    have e := bd i hi
    unfold v at e
    rw [identity i hi g,abs_div,abs_of_pos νp,div_le_iff₀ νp] at e
    exact e.trans_eq (by unfold M Q retainedDetuningBudget; ring)
  refine ⟨height,multiplier,trans,?_⟩
  intro i hi g
  exact actual_horizontal_detuning_column g r1 rp hp.le Cp
    (by unfold retainedDetuningBudget retainedPhysicalSlopeBudget; positivity)
    (columns i hi).2 (columns i hi).1 (height i (by omega) g)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
