module
public import RKPilot.GeneralTableau.MatchedCommonSharpPhysicalColumns
import all RKPilot.GeneralTableau.MatchedCommonFiniteSecantDamping
import all RKPilot.GeneralTableau.MatchedCommonHermiteFlowProfile

/-! R30. The actual common-target scalar multiplier and actual numerical
mesh have their canonical leading terms on the retained cells. In
particular the horizontal fibre column has the missing small-radius
weight, so there is no h/r restriction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

def hermiteSlopeErrorBudget (U : Uniform) : ℝ :=
  32*actualExcessBudget U*(1+detuningWidth U)+16*detuningWidth U

theorem hermite_slope_error_budget_nonneg {U : Uniform} (valid : U.valid) :
    0≤hermiteSlopeErrorBudget U := by
  unfold hermiteSlopeErrorBudget
  have := (actual_excess_budget_pos valid).le
  have := detuningWidth_nonneg U
  positivity

theorem actual_comparator_parabolic_slope {U : Uniform} {f : Selection} {w : Wing} {r L u : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r) (u0 : 0≤u) (ub : u≤15*U.δ/16) :
    |comparatorFlowSlope f w r (u,L)-2*u|≤hermiteSlopeErrorBudget U*r*(u+r) := by
  let g := actualFlowExcess f w r L (u/r)
  let A := comparatorFast f w r (u,L)
  let W := detuningWidth U
  have W0 := detuningWidth_nonneg U
  have A0 := (actual_excess_budget_pos valid).le
  have point : (u,L)∈comparatorRectangle U := ⟨⟨u0,by linarith only [ub,valid.1]⟩,hl⟩
  have a := (geom.fast _ point).1
  have ap : 0<A := lt_of_lt_of_le (by norm_num) a
  have rx : r*(u/r)=u := by field_simp [rp.ne']
  have eq : A=1/2-g := by
    unfold A comparatorFast g actualFlowExcess
    simp only [rx]
    field_simp [rp.ne']; ring
  have buf : u/r≤15*(U.δ/r)/16 := by
    have b := div_le_div_of_nonneg_right ub rp.le
    convert b using 1
    ring
  have val := actual_excess_buffer_bound valid rp hl geom (div_nonneg u0 rp.le) buf
  have gbd : |g|≤actualExcessBudget U*(1+W)*r := by
    have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
    have b := mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le
    change |g|+|outward w*r*L|≤_ at val
    nlinarith only [val,abs_nonneg (outward w*r*L),mul_le_mul_of_nonneg_left r2 A0,mul_le_mul_of_nonneg_left b A0]
  have lbd : |outward w*r^2*L|≤r^2*W := by
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (detuning_le_width hl) (sq_nonneg r)
  have identity : comparatorFlowSlope f w r (u,L)-2*u=(2*u*g-outward w*r^2*L)/A := by
    unfold comparatorFlowSlope
    apply (eq_div_iff ap.ne').mpr
    change ((u-outward w*r^2*L)/A-2*u)*A=_
    rw [sub_mul,div_mul_cancel₀ _ ap.ne',eq]
    ring
  rw [identity,abs_div,abs_of_pos ap]
  apply (div_le_iff₀ ap).mpr
  have n : |2*u*g-outward w*r^2*L|≤2*u*(actualExcessBudget U*(1+W)*r)+r^2*W := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*u)]
    exact add_le_add (mul_le_mul_of_nonneg_left gbd (by positivity)) lbd
  have B0 := hermite_slope_error_budget_nonneg valid
  have b := mul_le_mul_of_nonneg_right a (show 0≤hermiteSlopeErrorBudget U*r*(u+r) by positivity)
  unfold hermiteSlopeErrorBudget at b ⊢
  nlinarith only [n,b,mul_nonneg (show 0≤actualExcessBudget U*(1+detuningWidth U) by positivity) (sq_nonneg r),
    mul_nonneg W0 (mul_nonneg rp.le u0)]

def hermiteAverageSlopeBudget (U : Uniform) : ℝ := 6*hermiteSlopeErrorBudget U+10

theorem hermite_average_slope_budget_pos {U : Uniform} (valid : U.valid) :
    0<hermiteAverageSlopeBudget U := by
  unfold hermiteAverageSlopeBudget
  have := hermite_slope_error_budget_nonneg valid
  linarith

theorem actual_averaged_parabolic_slope {U : Uniform} {f : Selection} {w : Wing} {r h L ζ ξ : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (_h0 : 0≤h) (h1 : h≤1)
    (hl : L∈Icc U.Llo U.Lhi) (geom : ActualFlowComparatorGeometry U f w r)
    (hz : ζ∈Icc 0 (15*U.δ/16)) (hx : ξ∈Icc 0 (15*U.δ/16)) (gap : |ξ-ζ|≤5*(h*r^2)) :
    |averagedComparatorSlope f w r ζ ξ L-2*ζ|≤hermiteAverageSlopeBudget U*r*(ζ+r) := by
  let u := fun s : ℝ=>ξ+s*(ζ-ξ)
  let G := fun s : ℝ=>comparatorFlowSlope f w r (u s,L)
  let D := hermiteSlopeErrorBudget U
  have D0 := hermite_slope_error_budget_nonneg valid
  have maps (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : u s∈Icc 0 (15*U.δ/16) := by
    have e := (convex_Icc 0 (15*U.δ/16)) hx hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
    convert e using 1
    unfold u
    ring
  have mr (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (u s,L)∈comparatorRectangle U := by
    exact ⟨⟨(maps s hs).1,(maps s hs).2.trans (by linarith only [valid.1])⟩,hl⟩
  have gc : ContinuousOn G (Icc 0 1) := (comparator_slope_continuousOn geom).comp
    (show Continuous (fun s=>(u s,L)) by unfold u; fun_prop).continuousOn mr
  have bd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : |G s-2*ζ|≤hermiteAverageSlopeBudget U*r*(ζ+r) := by
    have v := actual_comparator_parabolic_slope valid rp r1 hl geom (maps s hs).1 (maps s hs).2
    have d : |u s-ζ|≤5*r^2 := by
      rw [show u s-ζ=(1-s)*(ξ-ζ) by unfold u; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have e := mul_le_mul (show 1-s≤1 by linarith only [hs.1]) gap (abs_nonneg _) zero_le_one
      have b := mul_le_mul_of_nonneg_right h1 (show 0≤5*r^2 by positivity)
      nlinarith only [e,b]
    have ubd : u s+r≤6*(ζ+r) := by
      have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
      nlinarith only [(abs_le.mp d).2,r2,hz.1]
    have eb : |2*u s-2*ζ|≤10*r^2 := by
      rw [show 2*u s-2*ζ=2*(u s-ζ) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [d]
    rw [show G s-2*ζ=(G s-2*u s)+(2*u s-2*ζ) by ring]
    refine (abs_add_le ..).trans ?_
    have a := mul_le_mul_of_nonneg_left ubd (mul_nonneg D0 rp.le)
    unfold hermiteAverageSlopeBudget
    change |G s-2*u s|≤D*r*(u s+r) at v
    nlinarith only [v,eb,a,mul_nonneg rp.le hz.1]
  have i : IntervalIntegrable G volume 0 1 := gc.intervalIntegrable_of_Icc (by norm_num)
  have e := chord_average_abs_bound (gc.sub continuousOn_const) bd
  change |∫ s in (0:ℝ)..1,G s-2*ζ|≤hermiteAverageSlopeBudget U*r*(ζ+r) at e
  rw [intervalIntegral.integral_sub i intervalIntegrable_const] at e
  simpa [averagedComparatorSlope,G,u] using e

private theorem near_parabolic_chord {p c : Plane} {r h s : ℝ}
    (rp : 0<r) (r1 : r≤1) (_h0 : 0≤h) (h1 : h≤1)
    (p0 : 0≤p.1) (c0 : 0≤c.1)
    (pg : |p.1^2-p.2|≤r^2) (cg : |c.1^2-c.2|≤4*r^2)
    (gap : |c.1-p.1|≤5*(h*r^2)) (hs : s∈Icc (0:ℝ) 1) :
    |(comparatorChord p c s).1^2-(comparatorChord p c s).2|≤40*r^2 ∧
    |(comparatorChord p c s).1|+r^2≤6*(p.1+r^2) := by
  let q := comparatorChord p c s
  have e : q.1^2-q.2=(1-s)*(c.1^2-c.2)+s*(p.1^2-p.2)-s*(1-s)*(p.1-c.1)^2 := by
    unfold q comparatorChord
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    ring
  have s0 := hs.1
  have s1 := hs.2
  have a : 0≤1-s := sub_nonneg.mpr s1
  have b : |p.1-c.1|≤5*r^2 := by
    rw [abs_sub_comm]
    exact gap.trans (by nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0≤5*r^2 by positivity)])
  have ss : s*(1-s)≤1 := by nlinarith only [sq_nonneg s,s1]
  have r2 : r^2≤1 := pow_le_one₀ rp.le r1
  have dd : (p.1-c.1)^2≤25*r^2 := by
    have e := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at e
    nlinarith only [e,mul_le_mul_of_nonneg_right r2 (show 0≤25*r^2 by positivity)]
  constructor
  · change |q.1^2-q.2|≤_
    rw [e]
    refine ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg s0,abs_of_nonneg (mul_nonneg s0 a),
      abs_of_nonneg (sq_nonneg (p.1-c.1))]
    have bb := mul_le_mul ss dd (sq_nonneg _) zero_le_one
    nlinarith only [bb,mul_le_mul_of_nonneg_left cg a,mul_le_mul_of_nonneg_left pg s0,mul_nonneg s0 (sq_nonneg r)]
  · have e : q.1=(1-s)*c.1+s*p.1 := by
      unfold q comparatorChord
      simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
      ring
    rw [e,abs_of_nonneg (by positivity)]
    have cb : c.1≤p.1+5*r^2 := by linarith only [(abs_le.mp b).1]
    have ca := mul_le_mul_of_nonneg_left cb a
    nlinarith only [ca,mul_nonneg s0 (sq_nonneg r),p0]

/-- Algebraic estimate of the actual two-source quotient, with the
fast-column weight supplied by the simultaneous physical rows. -/
private theorem sharp_finite_multiplier_algebra {X Y Vx Vy e ζ r h C D S : ℝ}
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (ζ0 : 0≤ζ) (ζS : ζ≤S) (C0 : 0≤C) (D0 : 0≤D)
    (xlo : 3/4≤X) (den : 3/4≤1-(-Y/X)*e)
    (tx : |X-1|≤6*C*h*(ζ+r^2)) (ty : |Y-h|≤6*C*h^2*(ζ+r^2))
    (vx : |Vx|≤C*h*r^2) (vy : |Vy-1|≤C*h^2*r^2)
    (es : |e-2*ζ|≤D*r*(ζ+r)) :
    let Bmax := 2*(1+6*C*(S+1))
    let K := 2*(C*(1+Bmax)+(24*C+2*Bmax)*(2+D)+D)
    |finiteComparatorMultiplier X Y Vx Vy e-1+2*h*ζ|≤K*(h^2*(ζ+r)^2+h*r*(ζ+r)) := by
  let B := Y/X
  let A := 1+B*e
  let N := Vy-B*Vx
  let Z := ζ+r
  let Bmax := 2*(1+6*C*(S+1))
  let K := 2*(C*(1+Bmax)+(24*C+2*Bmax)*(2+D)+D)
  have S0 := ζ0.trans ζS
  have B0 : 0≤Bmax := by unfold Bmax; positivity
  have Zp : 0<Z := by unfold Z; positivity
  have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
  have r21 : r^2≤1 := r2.trans r1
  have xp : 0<X := lt_of_lt_of_le (by norm_num) xlo
  have A34 : 3/4≤A := by unfold A B; simpa only [neg_div,neg_mul,sub_neg_eq_add] using den
  have Ap : 0<A := lt_of_lt_of_le (by norm_num) A34
  have Bd : |B-h|≤24*C*h^2*(ζ+r^2) := by
    unfold B
    rw [show Y/X-h=((Y-h)-h*(X-1))/X by field_simp [xp.ne']; ring,abs_div,abs_of_pos xp]
    apply (div_le_iff₀ xp).mpr
    have a := abs_sub (Y-h) (h*(X-1))
    rw [abs_mul,abs_of_pos hp] at a
    have b := mul_le_mul_of_nonneg_left tx hp.le
    have c := mul_le_mul_of_nonneg_right xlo (show 0≤24*C*h^2*(ζ+r^2) by positivity)
    nlinarith only [a,b,c,ty,show 0≤C*h^2*(ζ+r^2) by positivity]
  have Bb : |B|≤Bmax*h := by
    have a := abs_add_le (B-h) h
    rw [sub_add_cancel,abs_of_pos hp] at a
    -- Use the sharper factor of 2 from the unsplit Y column here.
    unfold B at a ⊢
    rw [abs_div,abs_of_pos xp]
    apply (div_le_iff₀ xp).mpr
    have y := abs_add_le (Y-h) h
    rw [sub_add_cancel,abs_of_pos hp] at y
    have b := mul_le_mul_of_nonneg_right h1 (show 0≤6*C*h*(ζ+r^2) by positivity)
    have c := mul_le_mul_of_nonneg_left (show ζ+r^2≤S+1 by linarith only [ζS,r21]) (show 0≤6*C*h by positivity)
    have k := mul_le_mul_of_nonneg_right xlo (show 0≤Bmax*h by positivity)
    unfold Bmax at k
    nlinarith only [y,ty,b,c,k,hp.le,show 0≤C*h*(S+1) by positivity]
  have eB : |e|≤(2+D)*Z := by
    have a := abs_add_le (e-2*ζ) (2*ζ)
    rw [sub_add_cancel,abs_of_nonneg (show 0≤2*ζ by positivity)] at a
    have b := mul_le_mul_of_nonneg_right r1 (show 0≤D*Z by positivity)
    unfold Z at b ⊢
    nlinarith only [a,es,b,rp.le]
  have nB : |N-1|≤C*(1+Bmax)*h^2*r^2 := by
    unfold N
    rw [show Vy-B*Vx-1=(Vy-1)-B*Vx by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have a := mul_le_mul Bb vx (abs_nonneg _) (by positivity)
    nlinarith only [a,vy]
  have be : |B*e-2*h*ζ|≤24*C*(2+D)*h^2*Z^2+D*h*r*Z := by
    rw [show B*e-2*h*ζ=(B-h)*e+h*(e-2*ζ) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hp]
    have bd : |B-h|≤24*C*h^2*Z := Bd.trans (by
      have a := mul_le_mul_of_nonneg_left r2 (show 0≤24*C*h^2 by positivity)
      unfold Z
      nlinarith only [a])
    have a := mul_le_mul bd eB (abs_nonneg _) (by positivity)
    have c := mul_le_mul_of_nonneg_left es hp.le
    nlinarith only [a,c]
  have cross : |2*h*ζ*(B*e)|≤2*Bmax*(2+D)*h^2*Z^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*h*ζ),abs_mul]
    have a := mul_le_mul Bb eB (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_left a (show 0≤2*h*ζ by positivity)
    have zle : ζ≤Z := by unfold Z; linarith only [rp]
    have c := mul_le_mul_of_nonneg_right zle (show 0≤2*Bmax*(2+D)*h^2*Z by positivity)
    nlinarith only [b,c]
  have form : finiteComparatorMultiplier X Y Vx Vy e-1+2*h*ζ=
      ((N-1)-(B*e-2*h*ζ)+2*h*ζ*(B*e))/A := by
    unfold finiteComparatorMultiplier
    simp only [neg_div,neg_mul,sub_neg_eq_add,←sub_eq_add_neg]
    change N/A-1+2*h*ζ=_
    field_simp [Ap.ne']
    unfold A
    ring
  rw [form,abs_div,abs_of_pos Ap]
  have K0 : 0≤K := by unfold K; positivity
  apply (div_le_iff₀ Ap).mpr
  have total : |(N-1)-(B*e-2*h*ζ)+2*h*ζ*(B*e)|≤
      C*(1+Bmax)*h^2*r^2+(24*C*(2+D)*h^2*Z^2+D*h*r*Z)+2*Bmax*(2+D)*h^2*Z^2 := by
    exact ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)).trans (add_le_add (add_le_add nB be) cross)
  have z2 : r^2≤Z^2 := pow_le_pow_left₀ rp.le (by unfold Z; linarith only [ζ0]) 2
  have b := mul_le_mul_of_nonneg_left z2 (show 0≤C*(1+Bmax)*h^2 by positivity)
  have c := mul_le_mul_of_nonneg_right A34 (show 0≤K*(h^2*Z^2+h*r*Z) by positivity)
  unfold K at c
  change _≤K*(h^2*Z^2+h*r*Z)*A
  unfold K
  nlinarith only [total,b,c,show 0≤C*(1+Bmax)*h^2*Z^2 by positivity,
    show 0≤(24*C+2*Bmax)*(2+D)*h^2*Z^2 by positivity,show 0≤D*h^2*Z^2 by positivity,
    show 0≤C*(1+Bmax)*h*r*Z by positivity,show 0≤(24*C+2*Bmax)*(2+D)*h*r*Z by positivity,
    show 0≤D*h*r*Z by positivity]

def sharpHermiteMultiplierBudget (U : Uniform) (C : ℝ) : ℝ :=
  let D := hermiteAverageSlopeBudget U
  let Bmax := 2*(1+6*C*(U.δ+1))
  2*(C*(1+Bmax)+(24*C+2*Bmax)*(2+D)+D)

theorem sharp_hermite_multiplier_budget_nonneg {U : Uniform} {C : ℝ} (valid : U.valid) (C0 : 0≤C) :
    0≤sharpHermiteMultiplierBudget U C := by
  unfold sharpHermiteMultiplierBudget
  have := (hermite_average_slope_budget_pos valid).le
  have := valid.1.le
  dsimp only
  positivity

set_option maxHeartbeats 4000000 in
/-- Sharp leading multiplier and mesh on precisely the actual R27
two-input edge, including the true comparator inverse source. -/
theorem actual_sharp_hermite_cell {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C27 C Cl Kmesh L K : ℝ} {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C270 : 0≤C27) (C0 : 0≤C) (small : C27*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C27)
    (sharp : ActualSharpFoldCells (ρ:=ρ) T U d r h C)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (shift : |heightShift T| *(h*r)^2≤1/16)
    (pbuf : p.1≤15*U.δ/16)
    (ξbuf : shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)≤15*U.δ/16)
    (pgap : |(p.2-p.1^2)/r^2+1/2|≤K*r)
    (band : |(p.2-p.1^2)/r^2+1/2|≤1/64) :
    let H := h*r
    let z := p.1/r
    let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
    let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
    M∈Icc (1/2:ℝ) 2 ∧
    |M-1+2*H*z|≤sharpHermiteMultiplierBudget U C*H*(r+H)*(1+z)^2 ∧
    |z-q.1/r-H/2|≤(K+C)*H*(r+H)*(1+z) := by
  let H := h*r
  let z := p.1/r
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let c := shiftedFlowInput T f w r h (ξ,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let X := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
  let Y := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
  let Vx := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (1,0)
  let Vy := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (0,1)
  let e := averagedComparatorSlope f w r p.1 ξ L
  let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
  have νp := sq_pos_of_pos rp
  have Hp : 0<H := mul_pos hp rp
  have p0 := edge.numericalSource.1
  have ξ0 : 0≤ξ := edge.source.1.1.le
  have z0 : 0≤z := div_nonneg p0 rp.le
  have rz : r*z=p.1 := by unfold z; field_simp [rp.ne']
  have hl := edge.targetRoom.2
  have pr := edge.numericalRoom
  have cr : ‖c‖<d/2 := edge.source.2.2.2.1
  have gap : |ξ-p.1|≤5*(h*r^2) := edge.source.2.1
  have pfast : |p.1^2-p.2|≤r^2 := by
    have a := abs_le.mp band
    apply abs_le.mpr
    have b := mul_le_mul_of_nonneg_right a.1 νp.le
    have c := mul_le_mul_of_nonneg_right a.2 νp.le
    have eq : (p.2-p.1^2)/r^2*r^2=p.2-p.1^2 := by field_simp [rp.ne']
    constructor <;> nlinarith only [b,c,eq,sq_nonneg r]
  have cfast : |c.1^2-c.2|≤4*r^2 := by
    have fast := geom.fast (ξ,L) ⟨Ioo_subset_Icc_self edge.source.1,hl⟩
    have a : 0≤ξ^2-orientedFlowHeight f w (ξ,L) := by
      have e := (le_div_iff₀ νp).mp fast.1
      nlinarith only [e,sq_nonneg r]
    have b : ξ^2-orientedFlowHeight f w (ξ,L)≤3*r^2 := (div_le_iff₀ νp).mp fast.2
    change |ξ^2-(orientedFlowHeight f w (ξ,L)+heightShift T*h^2*r^4)|≤_
    rw [show ξ^2-(orientedFlowHeight f w (ξ,L)+heightShift T*h^2*r^4)=
        (ξ^2-orientedFlowHeight f w (ξ,L))-heightShift T*h^2*r^4 by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg a,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h),abs_of_nonneg (pow_nonneg rp.le 4)]
    nlinarith only [b,mul_le_mul_of_nonneg_right shift (sq_nonneg r),sq_nonneg r]
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord p c s,L) :=
    cells.regular w L hl _ (comparator_chord_room pr cr hs).le
  have cb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      |(comparatorChord p c s).1^2-(comparatorChord p c s).2|≤40*r^2 ∧
      |(comparatorChord p c s).1|+r^2≤6*(p.1+r^2) :=
    near_parabolic_chord rp r1 hp.le h1 p0 ξ0 pfast cfast gap hs
  have cols (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := sharp.sharp w L hl _ (comparator_chord_room pr cr hs).le (cb s hs).1
  have tx : |X-1|≤6*C*h*(p.1+r^2) := averaged_physical_column_from_bound reg (.fst ℝ ℝ ℝ) (1,0)
    (fun s hs=>(cols s hs).1.trans (by
      have a := mul_le_mul_of_nonneg_left (cb s hs).2 (show 0≤C*h by positivity)
      linarith only [a]))
  have ty : |Y-h|≤6*C*h^2*(p.1+r^2) := averaged_physical_column_from_bound reg (.fst ℝ ℝ ℝ) (0,1)
    (fun s hs=>(cols s hs).2.1.trans (by
      have a := mul_le_mul_of_nonneg_left (cb s hs).2 (show 0≤C*h^2 by positivity)
      linarith only [a]))
  have vx : |Vx|≤C*h*r^2 := by
    have a := averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (1,0) (fun s hs=>by
      rw [sub_zero]; exact (cols s hs).2.2.2.1)
    simpa only [Vx,sub_zero] using a
  have vy : |Vy-1|≤C*h^2*r^2 := averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (0,1)
    (fun s hs=>(cols s hs).2.2.1)
  have es : |e-2*p.1|≤hermiteAverageSlopeBudget U*r*(p.1+r) :=
    actual_averaged_parabolic_slope valid rp r1 hp.le h1 hl geom ⟨p0,pbuf⟩ ⟨ξ0,ξbuf⟩ gap
  obtain ⟨xlo,den,mb,law⟩ := actual_finite_comparator_secant valid rp r1 hp.le C270 small geom cells edge
  have est := sharp_finite_multiplier_algebra rp r1 hp h1 p0 edge.numericalSource.2 C0
    (hermite_average_slope_budget_pos valid).le xlo den tx ty vx vy es
  dsimp only at est
  change |M-1+2*h*p.1|≤sharpHermiteMultiplierBudget U C*(h^2*(p.1+r)^2+h*r*(p.1+r)) at est
  have rc : 2*h*p.1=2*H*z := by unfold H; linear_combination -2*h*rz
  rw [rc] at est
  have mm : |M-1+2*H*z|≤sharpHermiteMultiplierBudget U C*H*(r+H)*(1+z)^2 := by
    apply est.trans
    have b : 0≤sharpHermiteMultiplierBudget U C := sharp_hermite_multiplier_budget_nonneg valid C0
    have id : h^2*(p.1+r)^2+h*r*(p.1+r)=H^2*(1+z)^2+H*r*(1+z) := by rw [←rz]; unfold H; ring
    rw [id]
    have c := mul_le_mul_of_nonneg_right (show 1+z≤(1+z)^2 by nlinarith only [sq_nonneg z,z0])
      (show 0≤sharpHermiteMultiplierBudget U C*H*r by positivity)
    nlinarith only [c]
  have dr := (sharp.sharp w L hl p pr.le (pfast.trans (by nlinarith only [sq_nonneg r]))).2.2.2.2
  rw [←edge.numericalStep,abs_of_nonneg p0] at dr
  have ge : |p.1^2-p.2-r^2/2|≤K*r^3 := by
    have id : p.1^2-p.2-r^2/2= -(r^2*((p.2-p.1^2)/r^2+1/2)) := by field_simp [rp.ne']; ring
    rw [id,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left pgap (sq_nonneg r)).trans_eq (by ring)
  have K0 : 0≤K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans pgap) rp
  have mesh : |z-q.1/r-H/2|≤(K+C)*H*(r+H)*(1+z) := by
    have id : r*(z-q.1/r-H/2)=p.1-q.1-h*r^2/2 := by unfold z H; field_simp [rp.ne']
    have a := abs_add_le (p.1-q.1-h*(p.1^2-p.2)) (h*(p.1^2-p.2-r^2/2))
    rw [show p.1-q.1-h*(p.1^2-p.2)+h*(p.1^2-p.2-r^2/2)=r*(z-q.1/r-H/2) by rw [id]; ring,
      abs_mul,abs_of_pos rp,abs_mul,abs_of_pos hp] at a
    have b := mul_le_mul_of_nonneg_left ge hp.le
    have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
    have c := mul_le_mul_of_nonneg_left r2 (show 0≤C*h^2*r^2 by positivity)
    apply (le_of_mul_le_mul_left ?_ rp)
    unfold H
    have dr' : |p.1-q.1-h*(p.1^2-p.2)|≤C*h^2*r^2*(r*z+r^2) := by rw [rz]; exact dr
    nlinarith only [a,b,c,dr',mul_nonneg (mul_nonneg K0 hp.le) (show 0≤r^3*z by positivity),
      show 0≤K*h^2*r^3*(1+z) by positivity,show 0≤C*h*r^3*(1+z) by positivity]
  exact ⟨mb,mm,mesh⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
