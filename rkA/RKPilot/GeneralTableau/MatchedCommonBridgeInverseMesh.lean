module
public import RKPilot.GeneralTableau.MatchedCommonBridgeDetuningTransport

/-! R26. Fixed-target inverse-source motion on the literal retained
physical stack. A local phase chart fixes the target radius while
L varies. The integer length is held fixed on this germ, not
differentiated as a function of L. The loss in the inverse
denominator is accumulated per physical distance, not per step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- The fixed-target continuation of every retained source of the
terminal chart. Its values at the central parameter are the actual
physical outward distances, without interpolating a discrete orbit. -/
def retainedBackwardRadius (q : ℕ→Plane→Plane) {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) (i : ℕ) (l : ℝ) : ℝ :=
  (q i (g.phase ((q j b).1,l),l)).1

theorem retained_backward_radius_at {q : ℕ→Plane→Plane} {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) (i : ℕ) :
    retainedBackwardRadius q g i b.2=(q i b).1 := by
  unfold retainedBackwardRadius
  rw [show ((q j b).1,b.2)=target (q j) b from rfl,g.atTarget]

private theorem fixed_target_phase_line {q : ℕ→Plane→Plane} {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) :
    HasDerivAt (fun l : ℝ=>(g.phase ((q j b).1,l),l))
      (fderiv ℝ g.phase (target (q j) b) (0,1),1) b.2 := by
  have dl : HasDerivAt (fun l : ℝ=>((q j b).1,l)) ((0,1):Plane) b.2 :=
    (hasDerivAt_const b.2 ((q j b).1)).prodMk (hasDerivAt_id' b.2)
  exact ((g.smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b.2 dl).prodMk (hasDerivAt_id' b.2)

theorem retained_backward_radius_regular {q : ℕ→Plane→Plane} {b : Plane} {j i : ℕ}
    (g : TargetChart (q j) b) (reg : ContDiffAt ℝ 2 (q i) b) :
    HasDerivAt (retainedBackwardRadius q g i)
      ((fderiv ℝ (q i) b (fderiv ℝ g.phase (target (q j) b) (0,1),1)).1) b.2 := by
  have d := fixed_target_phase_line g
  have e : (g.phase ((q j b).1,b.2),b.2)=b := Prod.ext g.atTarget rfl
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b.2
    ((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2 d e.symm)

theorem retained_backward_radius_terminal {q : ℕ→Plane→Plane} {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) :
    HasDerivAt (retainedBackwardRadius q g j) 0 b.2 := by
  have c : ContinuousAt (fun l : ℝ=>((q j b).1,l)) b.2 := continuousAt_const.prodMk continuousAt_id
  exact (hasDerivAt_const b.2 ((q j b).1)).congr_of_eventuallyEq (c.tendsto.eventually g.right)

/-- Differentiate a real edge while the downstream section is fixed.
The slope and detuning column of the incoming graph are evaluated
at the actual moving source, and the chain is then pulled back
through the actual base factor. -/
theorem retained_backward_radius_step {q : ℕ→Plane→Plane} {b : Plane} {j i : ℕ}
    {F : Plane×ℝ→Plane}
    (g : TargetChart (q j) b) (k : TargetChart (q i) b)
    (step : ∀ z,q (i+1) z=F (q i z,z.2))
    (reg : ContDiffAt ℝ 2 (q i) b)
    (fr : DifferentiableAt ℝ F (q i b,b.2))
    (pos : 0<(fderiv ℝ (q i) b (1,0)).1) :
    deriv (retainedBackwardRadius q g (i+1)) b.2=
      baseFactor (q i) (q (i+1)) b*deriv (retainedBackwardRadius q g i) b.2+
        horizontalColumn F k (0,1) := by
  let line := fun l : ℝ=>(g.phase ((q j b).1,l),l)
  let source := retainedBackwardRadius q g i
  let a := (fderiv ℝ (q i) b (fderiv ℝ g.phase (target (q j) b) (0,1),1)).1
  have dl := fixed_target_phase_line g
  have atB : line b.2=b := Prod.ext g.atTarget rfl
  have ds : HasDerivAt source a b.2 := retained_backward_radius_regular g reg
  have dt : HasDerivAt (fun l=>(q i (line l))) (fderiv ℝ (q i) b
      (fderiv ℝ g.phase (target (q j) b) (0,1),1)) b.2 :=
    (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2 dl atB.symm
  have toB := dl.continuousAt.tendsto
  change Tendsto line (𝓝 b.2) (𝓝 (line b.2)) at toB
  rw [atB] at toB
  have gEq : (fun l=>k.height (source l,l)) =ᶠ[𝓝 b.2] fun l=>(q i (line l)).2 :=
    toB.eventually k.on_image
  have targetEq : (source b.2,b.2)=target (q i) b := by
    exact Prod.ext (retained_backward_radius_at g i) rfl
  have dh := ((k.height_smooth reg).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2
    (ds.prodMk (hasDerivAt_id' b.2)) targetEq.symm
  have lift : HasDerivAt (fun l=>(q i (line l),l))
      (((a,fderiv ℝ k.height (target (q i) b) (a,1)),1):Plane×ℝ) b.2 := by
    have phys := (ds.prodMk (dh.congr_of_eventuallyEq gEq.symm)).prodMk (hasDerivAt_id' b.2)
    exact phys.congr_of_eventuallyEq (Eventually.of_forall fun l=>rfl)
  have src : (q i (line b.2),b.2)=(q i b,b.2) := by rw [atB]
  have dout := fr.hasFDerivAt.comp_hasDerivAt_of_eq b.2 lift src.symm
  have eq : (fun l=>(F (q i (line l),l)).1)=retainedBackwardRadius q g (i+1) := by
    funext l
    unfold retainedBackwardRadius
    rw [step]
  have nx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b.2 dout
  have nextD : HasDerivAt (retainedBackwardRadius q g (i+1)) (horizontalColumn F k (a,1)) b.2 := by
    change HasDerivAt (fun l=>(F (q i (line l),l)).1) _ b.2 at nx
    rw [eq] at nx
    exact nx
  rw [nextD.deriv,ds.deriv,horizontal_split,horizontal_spatial k step reg pos fr]
  ring

/-- Quantitative inverse-factor accumulation on a finite retained
mesh. The exponent involves the traveled physical distance
u_i-u_j rather than the number of cells; consequently no smallness
assumption on h/r is used. -/
theorem inverse_detuning_mesh_bound {u e β D : ℕ→ℝ} {j : ℕ}
    {r h C A : ℝ} (rp : 0<r) (hp : 0<h) (C0 : 0≤C) (A0 : 0≤A)
    (mesh : ∀ i<j, h*r^2/8≤u i-u (i+1))
    (base : ∀ i<j, 1/2≤β i ∧ |β i-1|≤C*h*r^2)
    (force : ∀ i<j, |e i|≤A*h*r^3)
    (law : ∀ i<j,D (i+1)=β i*D i+e i) (terminal : D j=0) :
    ∀ i≤j, |D i|≤8*A*r*(u i-u j)*Real.exp (16*C*(u i-u j)) := by
  have mono (k : ℕ) (hk : k≤j) : u j≤u (j-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have i : j-(k+1)+1=j-k := by omega
      have d := mesh (j-(k+1)) (by omega)
      rw [i] at d
      nlinarith only [d,ih (by omega),mul_pos hp (sq_pos_of_pos rp)]
  have cap (k : ℕ) (hk : k≤j) :
      |D (j-k)|≤8*A*r*(u (j-k)-u j)*Real.exp (16*C*(u (j-k)-u j)) := by
    induction k with
    | zero => simp [terminal]
    | succ k ih =>
      let i := j-(k+1)
      have hi : i<j := by dsimp [i]; omega
      have indexEq : i+1=j-k := by dsimp [i]; omega
      let a := u (i+1)-u j
      let b := u i-u (i+1)
      let Q := 8*A*r
      have a0 : 0≤a := by unfold a; rw [indexEq]; exact sub_nonneg.mpr (mono k (by omega))
      have b0 : 0≤b := by unfold b; nlinarith only [mesh i hi,mul_pos hp (sq_pos_of_pos rp)]
      have Q0 : 0≤Q := by unfold Q; positivity
      have βp : 0<β i := lt_of_lt_of_le (by norm_num) (base i hi).1
      have p := (abs_le.mp (base i hi).2).1
      have inv : 1≤β i*(1+16*C*b) := by
        have d := mul_le_mul_of_nonneg_left (mesh i hi) C0
        have c := mul_le_mul_of_nonneg_left (base i hi).1 (show 0≤16*C*b by positivity)
        unfold b at c
        unfold b
        nlinarith only [p,d,c]
      have inve : 1≤β i*Real.exp (16*C*b) := inv.trans
        (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (16*C*b)]) βp.le)
      have iden : β i*D i=D (i+1)-e i := by linarith only [law i hi]
      have tri := abs_sub (D (i+1)) (e i)
      rw [←iden,abs_mul,abs_of_pos βp] at tri
      have prev : |D (i+1)|≤Q*a*Real.exp (16*C*a) := by
        unfold a Q; rw [indexEq]; exact ih (by omega)
      have forc : |e i|≤Q*b := (force i hi).trans (by
        unfold Q b
        nlinarith only [mul_le_mul_of_nonneg_left (mesh i hi) (show 0≤A*r by positivity)])
      have ea : 1≤Real.exp (16*C*a) := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
      have td : β i*|D i|≤Q*(a+b)*Real.exp (16*C*a) := by
        nlinarith only [tri,prev,forc,mul_le_mul_of_nonneg_left ea (mul_nonneg Q0 b0)]
      have bb := mul_le_mul_of_nonneg_right td (Real.exp_nonneg (16*C*b))
      have cc := mul_le_mul_of_nonneg_right inve (abs_nonneg (D i))
      have last : |D i|≤Q*(a+b)*Real.exp (16*C*(a+b)) := by
        rw [show 16*C*(a+b)=16*C*a+16*C*b by ring,Real.exp_add]
        nlinarith only [bb,cc]
      change |D i|≤_
      unfold a b Q at last
      rw [show u (i+1)-u j+(u i-u (i+1))=u i-u j by ring] at last
      exact last
  intro i hi
  simpa only [Nat.sub_sub_self hi] using cap (j-i) (Nat.sub_le ..)

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h C K Csection Cdet Choriz L t : ℝ}
  {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ} {N : ℕ}

/-- Actual base distortion from R20's physical closed arc, expressed
in the joint target chart used for R26's moving detuning. -/
theorem same_arc_base_factor {i : ℕ}
    (arc : SectionArc T (canonicalDatum ρ) φ U w d r h L Csection S a N)
    (hi : i≤N) (ht : t∈Icc (3*U.δ/4) a)
    (reg : ∀ j≤N+1, ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S j) (t,L)) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let b := (t,L)
    |baseFactor (q i) (q (i+1)) b-1|≤Csection*h*r^2 ∧
      baseFactor (q i) (q (i+1)) b∈Icc (1/2:ℝ) (3/2) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let x := fun j t=>(arcCoordinates T (canonicalDatum ρ) φ w d r h L S j t).1
  have der (j : ℕ) (hj : j≤N+1) : deriv (x j) t=(fderiv ℝ (q j) (t,L) (1,0)).1 := by
    exact ((reg j hj).differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L)) |>.deriv
  have fact := (arc.distortion i hi t ht).2
  change |deriv (x (i+1)) t/deriv (x i) t-1|≤_ ∧ _ at fact
  rw [der (i+1) (by omega),der i (by omega)] at fact
  dsimp only
  exact ⟨fact.1.trans_eq (by ring),fact.2⟩

set_option maxHeartbeats 4000000 in
/-- At any chosen retained target the inverse-source derivatives
obey the genuine finite-cell recurrence, in a fixed-count *open*
phase germ. In particular at x=0 their physical size is O(r u_i),
or O(r z_i) after dividing by r. No fixed launch phase assumption
is made, and the terminal target is held exactly fixed. -/
theorem same_completed_inverse_mesh
    (rp : 0<r) (hp : 0<h) (C0 : 0≤Csection) (A0 : 0≤Choriz)
    (arc : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ a N)
    (ht : t∈Icc (3*U.δ/4) a)
    (stage : BranchRegular T (canonicalDatum ρ) U w d (r^2) h L)
    (reg : ∀ i≤N+1, ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (data : RetainedDetuningData (phaseImage T (canonicalDatum ρ) φ w d r h S) (t,L)
      (cell T (canonicalDatum ρ) w d (r^2) h) (N+1) r h (C*(1+Csection)) Cdet Choriz)
    {j : ℕ} (hj : j≤N+1)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S j) (t,L)) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let u := fun i=>(q i (t,L)).1
    let D := fun i=>deriv (retainedBackwardRadius q g i) L
    (∀ i≤j, HasDerivAt (retainedBackwardRadius q g i) (D i) L ∧
      |D i|≤8*Choriz*r*(u i-u j)*Real.exp (16*Csection*(u i-u j))) ∧
    D j=0 ∧
    ∀ i<j, ∀ k : TargetChart (q i) (t,L),
      D (i+1)=baseFactor (q i) (q (i+1)) (t,L)*D i+
        horizontalColumn (cell T (canonicalDatum ρ) w d (r^2) h) k (0,1) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let u := fun i=>(q i b).1
  let D := fun i=>deriv (retainedBackwardRadius q g i) L
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let β := fun i=>baseFactor (q i) (q (i+1)) b
  let e := fun i=>D (i+1)-β i*D i
  obtain ⟨m,live,keep⟩ := arc.retained t ht
  have mesh (i : ℕ) (hi : i<j) : h*r^2/8≤u i-u (i+1) := by
    have d := (keep.edge i (by omega)).2.1
    change h*r/8≤u i/r-u (i+1)/r at d
    rw [←sub_div,le_div_iff₀ rp] at d
    nlinarith only [d]
  have pos (i : ℕ) (hi : i≤N+1) : 0<(fderiv ℝ (q i) b (1,0)).1 :=
    projection_positive arc.arc hi ht (reg i hi)
  have rf (i : ℕ) (hi : i≤N) : ContDiffAt ℝ 2 F (q i b,L) :=
    cell_smooth (stage _ _ ((arc.arc.edge i hi t ht _).mpr rfl)).2
  have law (i : ℕ) (hi : i<j) (k : TargetChart (q i) b) :
      D (i+1)=β i*D i+horizontalColumn F k (0,1) :=
    retained_backward_radius_step (q:=q) (F:=F) g k (image_succ i) (reg i (by omega))
      ((rf i (by omega)).differentiableAt (by decide)) (pos i (by omega))
  have force (i : ℕ) (hi : i<j) : |e i|≤Choriz*h*r^3 := by
    obtain ⟨k⟩ := target_chart (reg i (by omega)) (pos i (by omega))
    unfold e
    rw [law i hi k,add_sub_cancel_left]
    exact data.horizontal i (by omega) k
  have term : D j=0 := (retained_backward_radius_terminal g).deriv
  have base (i : ℕ) (hi : i<j) : 1/2≤β i ∧ |β i-1|≤Csection*h*r^2 := by
    obtain ⟨err,range⟩ := same_arc_base_factor arc.arc (i:=i) (by omega) ht reg
    exact ⟨range.1,err⟩
  have exactLaw (i : ℕ) (_hi : i<j) : D (i+1)=β i*D i+e i := by
    unfold e; ring
  have bounds := inverse_detuning_mesh_bound (u:=u) (e:=e) (β:=β) (D:=D) (j:=j)
    (r:=r) (h:=h) (C:=Csection) (A:=Choriz) rp hp C0 A0 mesh base force exactLaw term
  refine ⟨fun i hi=>⟨?_,bounds i hi⟩,term,law⟩
  have dr := retained_backward_radius_regular g (reg i (by omega))
  change HasDerivAt (retainedBackwardRadius q g i) (deriv (retainedBackwardRadius q g i) b.2) b.2
  rw [dr.deriv]
  exact dr

/-- The corrected discrepancy at the actual moving launch whose
downstream target is fixed by g. Both flow and numerical
ordinates are evaluated at its own physical abscissa. This is the
terminal datum for inward corrected-error transport, not a
correction defined on the interior by extrapolating the collar. -/
def movingCorrectedLaunchError (q : ℕ→Plane→Plane) {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) (w : Wing) (r h : ℝ) (f : Graph)
    (V : Plane→ℝ) (l : ℝ) : ℝ :=
  let p := q 0 (g.phase ((q j b).1,l),l)
  let x := outward w*p.1
  p.2-f x l-h^2*r^4*V (x,l)

/-- R25 supplies this sharp error on the completed collar in both
base directions. Composing with the *actual moving inverse*
terminal chart preserves the full h³r⁴ physical first jet. The
bound on the moving source is obtained by inverse-mesh transport,
not by freezing the launch phase in the detuning derivative. -/
theorem moving_corrected_launch_jet
    {f : Graph} {V : Plane→ℝ} {Couter M : ℝ} {j : ℕ}
    (C0 : 0≤Couter) (h0 : 0≤h) (M0 : 0≤M)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S j) (t,L))
    (reg : ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S 0) (t,L))
    (err : ∀ z, FiniteJetBound 1 (Couter*h^3*r^4)
      (fun z=>(liftHeight φ (r^2) z.1 (S z)).2-f z.1 z.2-h^2*r^4*V z) z)
    (motion : |deriv (retainedBackwardRadius (phaseImage T (canonicalDatum ρ) φ w d r h S) g 0) L|≤M) :
    FiniteJetBound 1 ((1+M)*Couter*h^3*r^4)
      (movingCorrectedLaunchError (phaseImage T (canonicalDatum ρ) φ w d r h S) g w r h f V) L := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let u := retainedBackwardRadius q g 0
  let A := fun l : ℝ=>base w l (u l)
  let E := fun z : Plane=>(liftHeight φ (r^2) z.1 (S z)).2-f z.1 z.2-h^2*r^4*V z
  have eq : movingCorrectedLaunchError q g w r h f V=E∘A := by
    funext l
    let z := (g.phase ((q j b).1,l),l)
    have x : (q 0 z).1=z.1 := radius_base w z.2 z.1
    have y : (q 0 z).2=φ (outward w*z.1)+r^2*S (base w z.2 z.1) := rfl
    change (q 0 z).2-f (outward w*(q 0 z).1) l-h^2*r^4*V (outward w*(q 0 z).1,l)=
      (liftHeight φ (r^2) (outward w*(q 0 z).1) (S (base w l (q 0 z).1))).2-
        f (outward w*(q 0 z).1) l-h^2*r^4*V (outward w*(q 0 z).1,l)
    rw [x,y]
    rfl
  have base0 : (g.phase ((q j b).1,L),L)=b := Prod.ext g.atTarget rfl
  have lineReg : ContDiffAt ℝ 2 (fun l : ℝ=>(g.phase ((q j b).1,l),l)) L :=
    (g.smooth.comp L (contDiffAt_const.prodMk contDiffAt_id)).prodMk contDiffAt_id
  have qr : ContDiffAt ℝ 2 (q 0) (g.phase ((q j b).1,L),L) := by rw [base0]; exact reg
  have ureg : ContDiffAt ℝ 2 u L := (qr.comp (f:=fun l : ℝ=>(g.phase ((q j b).1,l),l)) L lineReg).fst
  have u1 : ContDiffAt ℝ 1 u L := ureg.of_le (by decide)
  have ar : ContDiffAt ℝ 1 A L := (contDiffAt_const.mul u1).prodMk contDiffAt_id
  have du := retained_backward_radius_regular g reg
  have ad : HasDerivAt A ((outward w*deriv u L,1):Plane) L := by
    have d : HasDerivAt u (deriv u L) L := by
      change HasDerivAt u (deriv u b.2) b.2
      rw [du.deriv]
      exact du
    exact (d.const_mul (outward w)).prodMk (hasDerivAt_id' L)
  have bound : ‖((outward w*deriv u L,1):Plane)‖≤1+M := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_one,abs_mul,
      show |outward w|=1 by cases w <;> norm_num [outward],one_mul]
    exact max_le (motion.trans (by linarith)) (by linarith)
  have e := err (A L)
  have ed : ‖fderiv ℝ E (A L)‖≤Couter*h^3*r^4 := by
    rw [←norm_iteratedFDeriv_one]
    exact e.bound 1 le_rfl
  have d := (e.regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt L ad
  rw [eq]
  refine firstJet_of (e.regular.comp L ar) ?_ ?_
  · exact e.value.trans (by nlinarith only [mul_nonneg M0 (show 0≤Couter*h^3*r^4 by positivity)])
  · rw [←norm_deriv_eq_norm_fderiv,d.deriv]
    have c := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ed bound (norm_nonneg _) (show 0≤Couter*h^3*r^4 by positivity))
    exact c.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
