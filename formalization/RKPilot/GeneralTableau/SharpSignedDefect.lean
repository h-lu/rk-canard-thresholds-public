module
public import RKPilot.GeneralTableau.SharpMomentInterface

/-! Exact signed cancellation in the endpoint-aligned defect.
The following identities use the actual RK stages, not a step on a
polynomial surrogate. In particular the analytic fast and slow
remainders are retained as differences of their actual evaluations. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback FlowLimit
noncomputable section

def heightShift {n : ℕ} (T : Table n) : ℝ := (Cubic.alpha T-Cubic.beta T)/2

def stageMean {n : ℕ} (T : Table n) (u : Fin n → ℝ) : ℝ :=
  ∑ i, T.2.1 i*u i

def stageRow {n : ℕ} (T : Table n) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, T.1 i j*u j

def rowContrast {n : ℕ} (T : Table n) (u : Fin n → ℝ) : ℝ :=
  stageMean T (stageRow T u)-stageMean T u/2

def scalarTrap {n : ℕ} (T : Table n) (u : Fin n → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  stageMean T u-(u₀+u₁)/2

variable {n : ℕ} {T : Table n}

theorem mean_add (u v : Fin n → ℝ) :
    stageMean T (fun i => u i+v i) = stageMean T u+stageMean T v := by
  simp [stageMean,mul_add,sum_add_distrib]

theorem mean_sub (u v : Fin n → ℝ) :
    stageMean T (fun i => u i-v i) = stageMean T u-stageMean T v := by
  simp [stageMean,mul_sub,sum_sub_distrib]

theorem mean_scale (a : ℝ) (u : Fin n → ℝ) :
    stageMean T (fun i => a*u i) = a*stageMean T u := by
  unfold stageMean
  simp_rw [show ∀ i, T.2.1 i*(a*u i) = a*(T.2.1 i*u i) by intro i; ring,← mul_sum]

theorem row_add (u v : Fin n → ℝ) :
    stageRow T (fun i => u i+v i) = fun i => stageRow T u i+stageRow T v i := by
  funext i
  simp [stageRow,mul_add,sum_add_distrib]

theorem row_sub (u v : Fin n → ℝ) :
    stageRow T (fun i => u i-v i) = fun i => stageRow T u i-stageRow T v i := by
  funext i
  simp [stageRow,mul_sub,sum_sub_distrib]

theorem row_scale (a : ℝ) (u : Fin n → ℝ) :
    stageRow T (fun i => a*u i) = fun i => a*stageRow T u i := by
  funext i
  unfold stageRow
  simp_rw [show ∀ j, T.1 i j*(a*u j) = a*(T.1 i j*u j) by intro j; ring,← mul_sum]

theorem contrast_add (u v : Fin n → ℝ) :
    rowContrast T (fun i => u i+v i) = rowContrast T u+rowContrast T v := by
  simp only [rowContrast,row_add,mean_add]
  ring

theorem contrast_sub (u v : Fin n → ℝ) :
    rowContrast T (fun i => u i-v i) = rowContrast T u-rowContrast T v := by
  simp only [rowContrast,row_sub,mean_sub]
  ring

theorem contrast_scale (a : ℝ) (u : Fin n → ℝ) :
    rowContrast T (fun i => a*u i) = a*rowContrast T u := by
  simp only [rowContrast,row_scale,mean_scale]
  ring

theorem mean_const (ord : orderTwo T) (a : ℝ) :
    stageMean T (fun _ => a) = a := by
  unfold stageMean
  rw [← sum_mul,ord.2.1,one_mul]

theorem contrast_const (ord : orderTwo T) (a : ℝ) :
    rowContrast T (fun _ => a) = 0 := by
  have eq : stageRow T (fun _ => a) = fun i => a*T.2.2 i := by
    funext i
    unfold stageRow
    rw [← sum_mul,ord.1 i,mul_comm]
  unfold rowContrast
  rw [eq,mean_scale,mean_const ord]
  change a*(∑ i,T.2.1 i*T.2.2 i)-a/2 = 0
  rw [ord.2.2]; ring

/-- These are merely the canonical parts subtracted from the **actual**
field. No jet approximation is asserted by their definition. -/
def fastExcess (V : Plane → Plane) (q : Plane) : ℝ :=
  (V q).1-(q.1^2-q.2)
def slowExcess (V : Plane → Plane) (q : Plane) : ℝ :=
  (V q).2-q.1

def fastStageRemainder {n : ℕ} (T : Table n) (V : Plane → Plane) (H : ℝ)
    (p q : Plane) (Z : Fin n → Plane) : ℝ :=
  H^2*rowContrast T (fun i => 2*p.1*(V (Z i)).1-(V (Z i)).2+H*T.2.2 i/2)+
    H*(stageMean T (fun i => ((Z i).1-p.1)^2-(H*T.2.2 i/2)^2)-
      ((q.1-p.1)^2-(H/2)^2)/2)+
    H*scalarTrap T (fun i => fastExcess V (Z i)) (fastExcess V p) (fastExcess V q)

def slowStageRemainder {n : ℕ} (T : Table n) (V : Plane → Plane) (H : ℝ)
    (p q : Plane) (Z : Fin n → Plane) : ℝ :=
  H^2*rowContrast T (fun i => (V (Z i)).1-1/2)+
    H*scalarTrap T (fun i => slowExcess V (Z i)) (slowExcess V p) (slowExcess V q)

/-- Exact component identities on any contained order-two stage
sample. The O(H³) canonical fast offset is extracted *algebraically*;
the remaining terms are signed differences, not separately estimated
RK and flow errors. -/
theorem signed_stage_defect (ord : orderTwo T) {V : Plane → Plane}
    {p q : Plane} {H : ℝ} {Z : Fin n → Plane}
    (stage : Stages T.1 V H p Z)
    (out : q = stepOutput T.2.1 V H p Z) :
    q.1-p.1-H/2*((V p).1+(V q).1) =
      heightShift T*H^3+fastStageRemainder T V H p q Z ∧
    q.2-p.2-H/2*((V p).2+(V q).2) = slowStageRemainder T V H p q Z := by
  let a := fun i => (V (Z i)).1
  let b := fun i => (V (Z i)).2
  let x := fun i => (Z i).1-p.1
  let y := fun i => (Z i).2-p.2
  let dx := q.1-p.1
  let dy := q.2-p.2
  let c := T.2.2
  have sx : x = fun i => H*stageRow T a i := by
    funext i
    have e := congrArg Prod.fst (stage i)
    change (Z i).1 = (p+H • ∑ j,T.1 i j • V (Z j)).1 at e
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul] at e
    change (Z i).1-p.1 = H*∑ j,T.1 i j*(V (Z j)).1
    linarith only [e]
  have sy : y = fun i => H*stageRow T b i := by
    funext i
    have e := congrArg Prod.snd (stage i)
    change (Z i).2 = (p+H • ∑ j,T.1 i j • V (Z j)).2 at e
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul] at e
    change (Z i).2-p.2 = H*∑ j,T.1 i j*(V (Z j)).2
    linarith only [e]
  have ox : dx = H*stageMean T a := by
    have e := congrArg Prod.fst out
    change q.1 = (p+H • ∑ i,T.2.1 i • V (Z i)).1 at e
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sum,smul_eq_mul] at e
    change q.1-p.1 = H*∑ i,T.2.1 i*(V (Z i)).1
    linarith only [e]
  have oy : dy = H*stageMean T b := by
    have e := congrArg Prod.snd out
    change q.2 = (p+H • ∑ i,T.2.1 i • V (Z i)).2 at e
    simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,smul_eq_mul] at e
    change q.2-p.2 = H*∑ i,T.2.1 i*(V (Z i)).2
    linarith only [e]
  have mx : stageMean T x = H*stageMean T (stageRow T a) := by rw [sx,mean_scale]
  have my : stageMean T y = H*stageMean T (stageRow T b) := by rw [sy,mean_scale]
  have xtrap : stageMean T x-dx/2 = H*rowContrast T a := by rw [mx,ox,rowContrast]; ring
  have ytrap : stageMean T y-dy/2 = H*rowContrast T b := by rw [my,oy,rowContrast]; ring
  have fastStages : a = fun i => (p.1^2-p.2)+2*p.1*x i-y i+(x i)^2+fastExcess V (Z i) := by
    funext i; dsimp [a,x,y,fastExcess]; ring
  have fastEnds : (V p).1+(V q).1 =
      2*(p.1^2-p.2)+2*p.1*dx-dy+dx^2+fastExcess V p+fastExcess V q := by
    dsimp [dx,dy,fastExcess]; ring
  have slowStages : b = fun i => p.1+x i+slowExcess V (Z i) := by
    funext i; dsimp [b,x,slowExcess]; ring
  have slowEnds : (V p).2+(V q).2 = 2*p.1+dx+slowExcess V p+slowExcess V q := by
    dsimp [dx,slowExcess]; ring
  have xbase : dx-H/2*((V p).1+(V q).1) =
      H^2*rowContrast T (fun i => 2*p.1*a i-b i)+
        H*(stageMean T (fun i => (x i)^2)-dx^2/2)+
        H*scalarTrap T (fun i => fastExcess V (Z i)) (fastExcess V p) (fastExcess V q) := by
    have m : stageMean T a = (p.1^2-p.2)+2*p.1*stageMean T x-stageMean T y+
        stageMean T (fun i => (x i)^2)+stageMean T (fun i => fastExcess V (Z i)) := by
      rw [fastStages,mean_add,mean_add,mean_sub,mean_add,mean_const ord,mean_scale]
    have r : rowContrast T (fun i => 2*p.1*a i-b i) = 2*p.1*rowContrast T a-rowContrast T b := by
      rw [contrast_sub,contrast_scale]
    rw [r,scalarTrap,fastEnds]
    linear_combination ox+H*m+2*p.1*H*xtrap-H*ytrap
  have ybase : dy-H/2*((V p).2+(V q).2) =
      H^2*rowContrast T a+
        H*scalarTrap T (fun i => slowExcess V (Z i)) (slowExcess V p) (slowExcess V q) := by
    have m : stageMean T b = p.1+stageMean T x+stageMean T (fun i => slowExcess V (Z i)) := by
      rw [slowStages,mean_add,mean_add,mean_const ord]
    rw [scalarTrap,slowEnds]
    linear_combination oy+H*m+H*xtrap
  have cTrap : rowContrast T c = Cubic.beta T-1/12 := by
    unfold rowContrast stageMean stageRow c Cubic.beta
    rw [ord.2.2]; ring
  have cSquare : stageMean T (fun i => (H*c i/2)^2) = H^2/4*(2*Cubic.alpha T+1/3) := by
    have eq : (fun i => (H*c i/2)^2) = fun i => (H^2/4)*(c i)^2 := by funext i; ring
    rw [eq,mean_scale]
    unfold stageMean c Cubic.alpha
    ring
  have aTrap : rowContrast T (fun i => 2*p.1*a i-b i+H*c i/2) =
      rowContrast T (fun i => 2*p.1*a i-b i)+(H/2)*(Cubic.beta T-1/12) := by
    rw [contrast_add,show (fun i => H*c i/2) = fun i => (H/2)*c i by funext i; ring,
      contrast_scale,cTrap]
  have fastRem : fastStageRemainder T V H p q Z =
      H^2*(rowContrast T (fun i => 2*p.1*a i-b i)+(H/2)*(Cubic.beta T-1/12))+
      H*(stageMean T (fun i => (x i)^2)-H^2/4*(2*Cubic.alpha T+1/3)-
        (dx^2-(H/2)^2)/2)+
      H*scalarTrap T (fun i => fastExcess V (Z i)) (fastExcess V p) (fastExcess V q) := by
    unfold fastStageRemainder
    change H^2*rowContrast T (fun i => 2*p.1*a i-b i+H*c i/2)+
      H*(stageMean T (fun i => (x i)^2-(H*c i/2)^2)-(dx^2-(H/2)^2)/2)+_ = _
    rw [aTrap,mean_sub,cSquare]
  have slowRem : slowStageRemainder T V H p q Z =
      H^2*rowContrast T a+H*scalarTrap T (fun i => slowExcess V (Z i)) (slowExcess V p) (slowExcess V q) := by
    unfold slowStageRemainder
    rw [contrast_sub,contrast_const ord,sub_zero]
  refine ⟨?_, ybase.trans slowRem.symm⟩
  change dx-H/2*((V p).1+(V q).1) = _
  rw [xbase,fastRem,heightShift]
  ring

/-- Use the real aligned factor, not an ideal Gaussian, to translate
the error by the same height on the two wings. -/
def correctedCellDefect (H q a₀ a₁ ρ : ℝ) : ℝ :=
  ρ-(1-alignedFactor H a₀ a₁)*q*H^2

theorem corrected_cell_identity {H q a₀ a₁ e₀ e₁ ρ : ℝ}
    (cell : e₀ = alignedFactor H a₀ a₁*e₁+ρ) :
    e₀-q*H^2 = alignedFactor H a₀ a₁*(e₁-q*H^2)+correctedCellDefect H q a₀ a₁ ρ := by
  rw [cell,correctedCellDefect]; ring

/-- Cancellation of the extracted canonical cubic contribution in the
normal equation. This identity still contains the exact real flow
chord error, both remaining component errors and the cross term.
It is not an assertion of a higher-order bound for these terms. -/
theorem corrected_defect_numerator {H q a₀ a₁ A₀ A₁ p₀ p₁ Ex Ey Ef R : ℝ}
    (den : 1+H*a₀/2 ≠ 0) (fast : Ex = q*H^3+R) :
    (1+H*a₀/2)*correctedCellDefect H q a₀ a₁
      (alignedDefect H a₀ A₀ A₁ p₀ p₁ Ex Ey Ef) =
      Ef-Ey+(p₀+p₁)/2*R-H/4*(A₁-A₀)*(p₁-p₀)+
        q*H^3*((p₀+p₁)/2-(a₀+a₁)/2) := by
  have de : 2+H*a₀ ≠ 0 := by intro h; apply den; linarith only [h]
  rw [fast,correctedCellDefect,alignedDefect,alignedFactor]
  field_simp [den,de]
  ring

/-- The literal signed remainder on an actual outward edge, after
extracting the common canonical height translation. The finite stage
sample belongs to the actual original vector field, at the two
numerical endpoints. No flow polynomial is substituted. -/
theorem actual_signed_stage_identity {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing}
    {d r h L : ℝ} {M : Selection} {Y : Plane → ℝ} {k j : ℕ} {z : ℕ → ℝ} {v : ℝ → ℝ}
    (rp : 0 < r) (hp : 0 < h) (region : U.stageRegion = Metric.ball 0 d) (ord : orderTwo T)
    (chain : PaperStoppedChain T J U w d r h L 0 M k z) (hj : j < k)
    (den : 1+(h*r)*v (z j)/2 ≠ 0) :
    let H := h*r
    let T' := inverseTable (oriented T w)
    let V := scaledRates J w r L
    let m := scaledReading r (innerHeight M U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let t := z j
    let s := z (j+1)
    let X := (t,m t)
    let Q := (s,m s)
    let A₀ := (V X).1
    let A₁ := (V Q).1
    let q := heightShift T
    let Ef := f s-f t-(s-t)/2*(p t+p s)
    let ρ := realCellDefect V m f p v H t s
    ∃ Z : Fin n → Plane,
      Stages T'.1 V H X Z ∧ Q = stepOutput T'.2.1 V H X Z ∧
      (1+H*v t/2)*correctedCellDefect H q (v t) (v s) ρ =
        Ef-slowStageRemainder T' V H X Q Z+
        (p t+p s)/2*fastStageRemainder T' V H X Q Z-
        H/4*(A₁-A₀)*(p s-p t)+q*H^3*((p t+p s)/2-(v t+v s)/2) := by
  dsimp only
  let H := h*r
  let T' := inverseTable (oriented T w)
  let V := scaledRates J w r L
  let m := scaledReading r (innerHeight M U w r) L
  let t := z j
  let s := z (j+1)
  let X := (t,m t)
  let Q := (s,m s)
  have br := (chain.return_branch j hj _).mpr rfl
  change branch T' (vector J (r^2) (r^2*L)) U.stageRegion (-w.sign) h
    (innerPoint w r (innerHeight M U w r) (t,L)) (innerPoint w r (innerHeight M U w r) (s,L)) at br
  rw [region,show -w.sign = outward w by cases w <;> norm_num [Wing.sign,outward],
    ← chart_reading rp w (innerHeight M U w r) L t,← chart_reading rp w (innerHeight M U w r) L s] at br
  obtain ⟨S,_,_,path,out⟩ := br
  let Z := fun i => innerRead w r (S h i)
  have eqs : Stages T'.1 V H X Z := by
    intro i
    have row := (path h ⟨hp.le,le_rfl⟩).1 i
    change S h i = stepOutput (T'.1 i) (vector J (r^2) (r^2*L)) (outward w*h) (physicalChart w r X) (S h) at row
    change Z i = stepOutput (T'.1 i) V H X Z
    dsimp [Z]
    rw [row,scale_row J w rp L h,inner_physical w rp]
  have outs : Q = stepOutput T'.2.1 V H X Z := by
    have e := congrArg (innerRead w r) out
    rw [inner_physical w rp,scale_row J w rp L h,inner_physical w rp] at e
    exact e
  have coord : orderTwo T' ∧ heightShift T' = heightShift T := by
    cases w
    · have e := Cubic.inverse_coordinates ord
      exact ⟨e.1,by unfold T' oriented heightShift; rw [e.2.1,e.2.2]⟩
    · have e := Cubic.inverse_coordinates ord
      have e' := Cubic.inverse_coordinates e.1
      exact ⟨e'.1,by unfold T' oriented heightShift; rw [e'.2.1,e'.2.2,e.2.1,e.2.2]⟩
  obtain ⟨fx,fy⟩ := signed_stage_defect coord.1 eqs outs
  rw [coord.2] at fx
  refine ⟨Z,eqs,outs,?_⟩
  unfold realCellDefect
  have h := corrected_defect_numerator (A₀ := (V X).1) (A₁ := (V Q).1) (q := heightShift T) (p₀ := spatialSlope J w r L (scaledReading r Y L) t)
    (p₁ := spatialSlope J w r L (scaledReading r Y L) s) (a₁ := v s)
    (Ey := Q.2-X.2-H/2*((V X).2+(V Q).2))
    (Ef := scaledReading r Y L s-scaledReading r Y L t-(s-t)/2*
      (spatialSlope J w r L (scaledReading r Y L) t+spatialSlope J w r L (scaledReading r Y L) s)) den fx
  dsimp [X,Q,t,s,H,m,V] at fx fy h ⊢
  rw [h,fy]

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
