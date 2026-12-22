module
public import RKPilot.GeneralTableau.NormalColumn
import all RKPilot.GeneralTableau.NormalColumn
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.Collar

/-! Local normal contraction and the inward strip for the two oriented RK maps. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- An enlarged base interval on the chosen wing. The two physical collars
lie in its interior. -/
def nearCollar (δ : ℝ) (w : Wing) (x : ℝ) : Prop := |x| ≤ 5*δ/2 ∧ w.sign*x ≤ -7*δ/16

theorem collar_near {δ : ℝ} (dp : 0 < δ) (w : Wing) {x : ℝ} (hx : x ∈ collar δ w) :
    nearCollar δ w x := by
  cases w <;> obtain ⟨lo,hi⟩ := hx <;> dsimp [collar,Wing.sign,nearCollar] at * <;>
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

/-- Linearized divided row. Its input at stage j is reconstructed from the
divided variables (X'_j/ν,V'_j) and the slope at that stage's own abscissa. -/
def dividedTangentRow (φ : ℝ → ℝ) (V : Plane → Plane) (ν τ v : ℝ)
    (b : Fin n → ℝ) (S : ℝ → Fin n → Plane) (p : ℝ → Plane) : Prop :=
  let X := fun (f : ℝ → Plane) => deriv (fun u => (f u).1) v/ν
  let Y := fun (f : ℝ → Plane) => deriv (fun u => dividedHeight φ ν (f u)) v
  let F := fun j =>
    let s := fun u => S u j
    fderiv ℝ V (s v) (X s,Y s+deriv φ (s v).1*X s)
  X p = τ*∑ j, b j*(F j).1 ∧
    Y p = 1+τ*(∑ j, b j*(F j).2)-deriv φ (p v).1*X p

/-- At a fixed base, these are the true divided stage rows and their first
normal column, the continued output, and its action on the closed strip. -/
def normalCell (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (D : Set Plane)
    (ν L h x A κ C : ℝ) (w : Wing) : Prop :=
  let V := vector J ν (ν*L)
  let Tq := oriented T w
  let τ := w.sign*h
  let q := liftHeight φ ν x
  ∃ S : ℝ → Fin n → Plane,
    let p := fun v => stepOutput Tq.2.1 V τ (q v) (S v)
    let N := fun v => dividedHeight φ ν (p v)
    (∀ v, |v| ≤ A+1 →
      ContDiffAt ℝ ω S v ∧
      (∀ i, dividedRow φ J ν L τ x v (Tq.1 i) (S v) (S v i) ∧
        dividedTangentRow φ V ν τ v (Tq.1 i) S (fun u => S u i) ∧
        ContDiffAt ℝ ω (fun u => dividedHeight φ ν (S u i)) v ∧
        |deriv (fun u => (S u i).1) v| ≤ C*h*ν ∧
        |deriv (fun u => dividedHeight φ ν (S u i)) v-1| ≤ C*h) ∧
      dividedRow φ J ν L τ x v Tq.2.1 (S v) (p v) ∧
      dividedTangentRow φ V ν τ v Tq.2.1 S p ∧
      (∀ dest, branch Tq V D w.sign h (q v) dest ↔ dest = p v) ∧
      ContDiffAt ℝ ω N v ∧ 1-3*h ≤ deriv N v ∧ deriv N v ≤ 1-κ*h) ∧
    (∀ v u, |v| ≤ A+1 → |u| ≤ A+1 → |N v-N u| ≤ (1-κ*h)*|v-u|) ∧
    ∀ v, |v| ≤ A → |N v| ≤ A-h

private theorem stage_selector {T : Table n} {V : Plane → Plane} {ν H B K η d τ : ℝ}
    {I : Set ℝ} (op : IsOpen I) {q : ℝ → Plane} (reg : ContDiff ℝ ω q)
    (dp : 0 < d) (slice : SliceBounds V ν d K η) (kp : 0 ≤ K)
    (row : A06.RowBound T.1 B) (small : |τ| * B*K ≤ 1/2) (ht : |τ| ≤ H)
    (paths : ∀ v ∈ I, Nonempty (StagePath T V d H B (q v))) :
    ∃ S : ℝ → Fin n → Plane, ∀ v ∈ I, ContDiffAt ℝ ω S v ∧
      ∃ s : StagePath T V d H B (q v), S v = s.stages τ := by
  classical
  let s := fun (v : ℝ) (hv : v ∈ I) => Classical.choice (paths v hv)
  let S := fun v => if hv : v ∈ I then (s v hv).stages τ else 0
  have sel (v : ℝ) (hv : v ∈ I) : S v = (s v hv).stages τ := by simp [S,hv]
  refine ⟨S,fun v hv => ⟨?_,s v hv,sel v hv⟩⟩
  let path := s v hv
  obtain ⟨_,g,hg,_,_,eq⟩ := stage_germ (path.inside τ ht) (path.rows τ ht) kp row slice.lip small
    (fun i => slice.regular _ ((norm_le_pi_norm _ i).trans (path.inside τ ht).le))
  have arg : ContDiffAt ℝ ω (fun u => (τ,q u)) v := contDiffAt_const.prodMk reg.contDiffAt
  apply (hg.comp v arg).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hv,arg.continuousAt.tendsto.eventually eq] with u hu sol
  rw [sel u hu]
  exact ((s u hu).unique τ ht _ ((pi_norm_le_iff_of_nonneg dp.le).mpr (fun i => by
    simpa using ball_subset_closedBall (sol.2 i))) sol.1).symm

private theorem height_derivative {φ : ℝ → ℝ} {f : ℝ → Plane} {v ν : ℝ} {l : Plane}
    (df : HasDerivAt f l v) (dg : DifferentiableAt ℝ φ (f v).1) :
    HasDerivAt (fun u => dividedHeight φ ν (f u)) ((l.2-deriv φ (f v).1*l.1)/ν) v := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v df
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v df
  exact (y.sub (dg.hasDerivAt.comp v x)).div_const ν

private theorem linearized_row {φ : ℝ → ℝ} {V : Plane → Plane} {ν τ x v : ℝ}
    {S : ℝ → Fin n → Plane} {p : ℝ → Plane} (b : Fin n → ℝ) (νp : 0 < ν)
    (reg : DifferentiableAt ℝ S v) (df : ∀ j, DifferentiableAt ℝ V (S v j))
    (atS : ∀ j, DifferentiableAt ℝ φ (S v j).1) (atP : DifferentiableAt ℝ φ (p v).1)
    (eq : ∀ᶠ u in 𝓝 v, p u = stepOutput b V τ (liftHeight φ ν x u) (S u)) :
    dividedTangentRow φ V ν τ v b S p := by
  let l := deriv S v
  have ds := hasDerivAt_pi.mp reg.hasDerivAt
  have dq : HasDerivAt (liftHeight φ ν x) (0,ν) v := by
    change HasDerivAt (fun u : ℝ => (x,φ x+ν*u)) (0,ν) v
    simpa using (hasDerivAt_const v x).prodMk (((hasDerivAt_id v).const_mul ν).const_add (φ x))
  let D := fun j => fderiv ℝ V (S v j)
  let W := ∑ j, b j • D j (l j)
  have dp : HasDerivAt p ((0,ν)+τ • W) v := (row_derivative (τ := τ) dq ds df b).congr_of_eventuallyEq eq
  let xs := fun (f : ℝ → Plane) => deriv (fun u => (f u).1) v/ν
  let ys := fun (f : ℝ → Plane) => deriv (fun u => dividedHeight φ ν (f u)) v
  have direction (j : Fin n) :
      (xs (fun u => S u j),ys (fun u => S u j)+deriv φ (S v j).1*xs (fun u => S u j)) =
        ν⁻¹ • l j := by
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v (ds j)
    have dy := height_derivative (ν := ν) (ds j) (atS j)
    change HasDerivAt (fun u => (S u j).1) (l j).1 v at dx
    dsimp only [xs,ys]; rw [dx.deriv,dy.deriv]
    ext <;> change _ = ν⁻¹ * _ <;> ring
  change xs p = τ*∑ j, b j*(D j (xs (fun u => S u j),ys (fun u => S u j)+deriv φ (S v j).1*xs (fun u => S u j))).1 ∧
    ys p = 1+τ*(∑ j, b j*(D j (xs (fun u => S u j),ys (fun u => S u j)+deriv φ (S v j).1*xs (fun u => S u j))).2)-deriv φ (p v).1*xs p
  simp_rw [direction,map_smul]
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v dp
  change HasDerivAt (fun u => (p u).1) (0+τ*W.1) v at dx
  have xp : xs p = τ*W.1/ν := by dsimp only [xs]; rw [dx.deriv,zero_add]
  have yp := (height_derivative (ν := ν) dp atP).deriv
  change ys p = (ν+τ*W.2-deriv φ (p v).1*(0+τ*W.1))/ν at yp
  rw [xp,yp]
  simp only [W,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_add]
  simp_rw [show ∀ a c : ℝ, a*(ν⁻¹*c) = ν⁻¹*(a*c) by intro a c; ring,← Finset.mul_sum]
  constructor <;> field_simp

private theorem row_travel {V : Plane → Plane} {q : Plane} {S : Fin n → Plane}
    {K B τ : ℝ} {b : Fin n → ℝ} (wt : ∑ j, |b j| ≤ B) (kp : 0 ≤ K) (bound : ∀ j, ‖V (S j)‖ ≤ K) :
    ‖stepOutput b V τ q S-q‖ ≤ |τ| *(B*K) := by
  rw [stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (weighted_sum b _ wt kp bound) (abs_nonneg _)

private theorem signed_slope {δ x y : ℝ} {φ : ℝ → ℝ} {w : Wing}
    (hx : nearCollar δ w x) (close : |y-x| ≤ δ/16) (slope : |deriv φ y-2*y| ≤ δ/8) :
    w.sign*deriv φ y ≤ -δ/2 := by
  obtain ⟨_,sx⟩ := hx
  obtain ⟨lo,hi⟩ := abs_le.mp slope
  obtain ⟨l,r⟩ := abs_le.mp close
  cases w <;> dsimp [Wing.sign] at * <;> linarith

private theorem normal_cell {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {δ d K B η ν L h x A M : ℝ}
    (w : Wing) (dp : 0 < δ) (δsmall : δ ≤ 1/8) (room : 3*δ < d/2)
    (b1 : 1 ≤ B) (k1 : 1 ≤ K) (η0 : 0 ≤ η) (νp : 0 < ν)
    (ηb : B*η ≤ 1/8) (hh : h ∈ Icc 0 (1/4:ℝ)) (stay : h*B*K ≤ δ/16)
    (acc : 2*h*B^2*K^2 ≤ 1/8) (slow : 2*B*K*ν ≤ δ/16)
    (hA : 1 ≤ A) (budget : ν*(A+2) ≤ d/8) (hx : nearCollar δ w x)
    (graph : ∀ t, |t| ≤ 3*δ → |φ t| ≤ d/4 ∧ ContDiffAt ℝ ω φ t ∧ |deriv φ t-2*t| ≤ δ/8)
    (slice : SliceBounds (vector J ν (ν*L)) ν d K η)
    (row : A06.RowBound (oriented T w).1 B) (wt : ∑ i, |(oriented T w).2.1 i| ≤ B)
    (one : ∑ i, (oriented T w).2.1 i = 1)
    (Mp : 0 ≤ M) (speed : ‖vector J ν (ν*L) (x,φ x)‖ ≤ M*ν)
    (inward : 4*B*M+1 ≤ (δ/8)*A) :
    normalCell T J φ (ball 0 d) ν L h x A (δ/8) (4*B*K) w := by
  let V := vector J ν (ν*L)
  let Tq := oriented T w
  let τ := w.sign*h
  let q := liftHeight φ ν x
  have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have ht : |τ| = h := by simp [τ,abs_mul,hs,abs_of_nonneg hh.1]
  have h0 := hh.1
  have kp : 0 ≤ K := by linarith
  have bp : 0 ≤ B := by linarith
  have dpos : 0 < d := by linarith
  have small : h*B*K ≤ 1/2 := by linarith
  have xb : |x| ≤ 3*δ := hx.1.trans (by linarith)
  have gb {y : ℝ} (hy : |y| ≤ 3*δ) : |deriv φ y| ≤ 1 := by
    have e := (graph y hy).2.2
    have b := norm_le_norm_sub_add (deriv φ y) (2*y)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
    linarith
  let I := {v : ℝ | |v| < A+2}
  have op : IsOpen I := isOpen_lt continuous_abs continuous_const
  have start (v : ℝ) (hv : v ∈ I) : ‖q v‖ ≤ d/2 := by
    refine norm_prod_le_iff.mpr ⟨xb.trans room.le,?_⟩
    change |φ x+ν*v| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    linarith only [(graph x xb).1,mul_le_mul_of_nonneg_left (le_of_lt hv : |v| ≤ A+2) νp.le,budget,dpos]
  have qr : ContDiff ℝ ω q := by unfold q liftHeight; fun_prop
  obtain ⟨S,sel⟩ := stage_selector op qr dpos slice kp row (ht ▸ small) ht.le (fun v hv =>
    stage_path Tq V dpos hh.1 b1 k1 row small (by linarith) slice.bounded slice.lip (q v) (start v hv))
  let p := fun v => stepOutput Tq.2.1 V τ (q v) (S v)
  let N := fun v => dividedHeight φ ν (p v)
  have actual (v : ℝ) (hv : v ∈ I) : Stages Tq.1 V τ (q v) (S v) ∧
      (∀ i, ‖S v i‖ < d) ∧ (∀ dest, branch Tq V (ball 0 d) w.sign h (q v) dest ↔ dest = p v) := by
    obtain ⟨s,id⟩ := (sel v hv).2
    refine ⟨id ▸ s.rows τ ht.le,fun i => ?_,fun dest => ?_⟩
    · rw [id]; exact (norm_le_pi_norm _ i).trans_lt (s.inside τ ht.le)
    · simpa [p,StagePath.out,τ,id] using s.branch_iff hs hh.1 le_rfl dest
  have travel (v : ℝ) (hv : v ∈ I) (b : Fin n → ℝ) (hb : ∑ i, |b i| ≤ B) :
      let z := stepOutput b V τ (q v) (S v)
      |z.1-x| ≤ δ/16 ∧ |z.1| ≤ 3*δ := by
    let z := stepOutput b V τ (q v) (S v)
    have bnd := (norm_fst_le (z-q v)).trans (row_travel hb kp
      (fun j => slice.bounded _ ((actual v hv).2.1 j).le))
    change |z.1-x| ≤ |τ| *(B*K) at bnd
    rw [ht,← mul_assoc] at bnd
    exact ⟨bnd.trans stay,by
      have tri := norm_le_norm_sub_add z.1 x
      change |z.1| ≤ |z.1-x|+|x| at tri
      linarith only [tri,bnd,stay,hx.1,dp]⟩
  have first (v : ℝ) (hv : |v| ≤ A+1) := (show v ∈ I by change |v| < A+2; linarith)
  have jets (v : ℝ) (hv : |v| ≤ A+1) :
      ContDiffAt ℝ ω S v ∧
      (∀ i, dividedRow φ J ν L τ x v (Tq.1 i) (S v) (S v i) ∧
        dividedTangentRow φ V ν τ v (Tq.1 i) S (fun u => S u i) ∧
        ContDiffAt ℝ ω (fun u => dividedHeight φ ν (S u i)) v ∧
        |deriv (fun u => (S u i).1) v| ≤ (4*B*K)*h*ν ∧
        |deriv (fun u => dividedHeight φ ν (S u i)) v-1| ≤ (4*B*K)*h) ∧
      dividedRow φ J ν L τ x v Tq.2.1 (S v) (p v) ∧
      dividedTangentRow φ V ν τ v Tq.2.1 S p ∧
      (∀ dest, branch Tq V (ball 0 d) w.sign h (q v) dest ↔ dest = p v) ∧
      ContDiffAt ℝ ω N v ∧ 1-3*h ≤ deriv N v ∧ deriv N v ≤ 1-(δ/8)*h := by
    have mem := first v hv
    obtain ⟨eq,inside,branchEq⟩ := actual v mem
    have reg := (sel v mem).1
    have dq : HasDerivAt q (0,ν) v := by
      change HasDerivAt (fun u : ℝ => (x,φ x+ν*u)) (0,ν) v
      simpa using (hasDerivAt_const v x).prodMk (((hasDerivAt_id v).const_mul ν).const_add (φ x))
    obtain ⟨pd,st,a,b,ha,hb,px,py⟩ := coupled_normal_column slice νp k1 b1 η0 ηb
      (ht ▸ small) (ht ▸ acc) row wt one dq (reg.differentiableAt (by decide)) inside
      (by filter_upwards [op.mem_nhds mem] with u hu using (actual u hu).1)
    change (deriv p v).1 = -(τ*ν*a) at px
    change (deriv p v).2 = ν+τ*ν*b at py
    have streg := hasDerivAt_pi.mp (reg.differentiableAt (by decide)).hasDerivAt
    have tr := travel v mem Tq.2.1 wt
    have outreg : ContDiffAt ℝ ω p v := by
      have df (i : Fin n) := (slice.regular _ (inside i).le).comp v (contDiffAt_pi.mp reg i)
      exact qr.contDiffAt.add ((ContDiffAt.sum (fun i _ => (df i).const_smul (Tq.2.1 i))).const_smul τ)
    have graphReg := (graph (p v).1 tr.2).2.1
    have nd : deriv N v = 1+h*(w.sign*b+(w.sign*deriv φ (p v).1)*a) := by
      rw [(height_derivative pd.hasDerivAt (graphReg.differentiableAt (by decide))).deriv,px,py]
      dsimp [τ]; field_simp; ring
    have rate (j : Fin n) := (slice.regular _ (inside j).le).differentiableAt (by decide)
    have atS (j : Fin n) : DifferentiableAt ℝ φ (S v j).1 := by
      have id : S v j = stepOutput (Tq.1 j) V τ (q v) (S v) := eq j
      exact (graph _ (id ▸ (travel v mem (Tq.1 j) (row j)).2)).2.1.differentiableAt (by decide)
    refine ⟨reg,?_,divided_row φ νp ..,linearized_row _ νp (reg.differentiableAt (by decide))
      rate atS (graphReg.differentiableAt (by decide)) (Eventually.of_forall fun _ => rfl),branchEq,?_,?_,?_⟩
    · intro i
      have si : S v i = stepOutput (Tq.1 i) V τ (q v) (S v) := eq i
      have xi := (si ▸ (travel v mem (Tq.1 i) (row i)).2 : |(S v i).1| ≤ 3*δ)
      have jx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v (streg i)
      have jy := height_derivative (ν := ν) (streg i) ((graph _ xi).2.1.differentiableAt (by decide))
      have dx := (norm_fst_le _).trans (st i)
      have dy := (norm_snd_le _).trans (st i)
      change |(deriv S v i).1-0| ≤ _ at dx
      change |(deriv S v i).2-ν| ≤ _ at dy
      rw [sub_zero,ht] at dx
      rw [ht] at dy
      refine ⟨si ▸ divided_row φ νp ..,linearized_row _ νp (reg.differentiableAt (by decide))
        rate atS (atS i) (by filter_upwards [op.mem_nhds mem] with u hu using (actual u hu).1 i),
        ((contDiffAt_pi.mp reg i).snd.sub (((graph _ xi).2.1).comp v (contDiffAt_pi.mp reg i).fst)).div_const ν,
        jx.deriv ▸ ?_,?_⟩
      · change |(deriv S v i).1| ≤ _
        nlinarith only [dx,mul_nonneg (mul_nonneg (mul_nonneg hh.1 bp) kp) νp.le]
      · rw [jy.deriv,show ((deriv S v i).2-deriv φ (S v i).1*(deriv S v i).1)/ν-1 =
            (((deriv S v i).2-ν)-deriv φ (S v i).1*(deriv S v i).1)/ν by field_simp; ring,
            abs_div,abs_of_pos νp,div_le_iff₀ νp]
        exact (abs_sub ..).trans (by rw [abs_mul]; nlinarith only [dy,mul_le_mul (gb xi) dx (abs_nonneg _) zero_le_one])
    · exact (outreg.snd.sub (graphReg.comp v outreg.fst)).div_const ν
    all_goals rw [nd]
    · have e : |w.sign*b| ≤ δ/16 := by simpa [abs_mul,hs] using hb.trans slow
      have g : |w.sign*deriv φ (p v).1| ≤ 1 := by simpa [abs_mul,hs] using gb tr.2
      have low : -3 ≤ w.sign*b+(w.sign*deriv φ (p v).1)*a := by
        linarith [(abs_le.mp e).1,mul_le_mul_of_nonneg_right (abs_le.mp g).1 (by linarith [ha.1] : 0 ≤ a),ha.2]
      nlinarith only [mul_le_mul_of_nonneg_left low hh.1]
    · have neg := signed_slope hx tr.1 (graph _ tr.2).2.2
      have e : |w.sign*b| ≤ δ/16 := by simpa [abs_mul,hs] using hb.trans slow
      have bd : w.sign*b+(w.sign*deriv φ (p v).1)*a ≤ -(δ/8) := by
        nlinarith only [(abs_le.mp e).2,mul_le_mul_of_nonneg_right neg (by linarith [ha.1] : 0 ≤ a),
          mul_le_mul_of_nonneg_left ha.1 dp.le,dp.le]
      nlinarith only [mul_le_mul_of_nonneg_left bd hh.1]
  have dj (v : ℝ) (hv : |v| ≤ A+1) := (jets v hv).2.2.2.2.2
  have sec (v u : ℝ) (hv : |v| ≤ A+1) (hu : |u| ≤ A+1) : |N v-N u| ≤ (1-(δ/8)*h)*|v-u| :=
    (convex_Icc (-(A+1)) (A+1)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t ht => (dj t (abs_le.mpr ht)).1.differentiableAt (by decide))
      (fun t ht => by
        obtain ⟨_,lo,hi⟩ := dj t (abs_le.mpr ht)
        have pos : 0 ≤ deriv N t := by linarith [hh.2]
        simpa [Real.norm_eq_abs,abs_of_nonneg pos] using hi) (abs_le.mp hu) (abs_le.mp hv)
  refine ⟨S,jets,sec,?_⟩
  intro v hv
  have z : (0:ℝ) ∈ I := by change |(0:ℝ)| < A+2; rw [abs_zero]; linarith
  obtain ⟨s,id⟩ := (sel 0 z).2
  have sp : ‖V (q 0)‖ ≤ M*ν := by simpa [V,q,liftHeight] using speed
  have qs := start 0 z
  have speedStage (j : Fin n) : ‖V (S 0 j)‖ ≤ 2*(M*ν) := by
    have tri := norm_le_norm_sub_add (V (S 0 j)) (V (q 0))
    have changeV := slice.lip _ _ ((actual 0 z).2.1 j).le (qs.trans (by linarith))
    have t := s.travel τ ht.le j
    rw [ht,← id] at t
    have t' := mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left sp (by positivity))) kp
    nlinarith only [tri,changeV,t',sp,mul_le_mul_of_nonneg_right small (mul_nonneg Mp νp.le)]
  have move := row_travel (q := q 0) (τ := τ) wt (by positivity) speedStage
  change ‖p 0-q 0‖ ≤ |τ| *(B*(2*(M*ν))) at move
  rw [ht] at move
  have base := (norm_fst_le (p 0-q 0)).trans move
  change |(p 0).1-x| ≤ _ at base
  have vertical := (norm_snd_le (p 0-q 0)).trans move
  change |(p 0).2-(φ x+ν*0)| ≤ _ at vertical
  simp only [mul_zero,add_zero] at vertical
  have graphSec : |φ (p 0).1-φ x| ≤ |(p 0).1-x| := by
    have b := (convex_Icc (-(3*δ)) (3*δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t ht => (graph t (abs_le.mpr ht)).2.1.differentiableAt (by decide))
      (fun t ht => gb (abs_le.mpr ht)) (abs_le.mp xb) (abs_le.mp (travel 0 z Tq.2.1 wt).2)
    simpa only [one_mul,Real.norm_eq_abs,p] using b
  have atZero : |N 0| ≤ 4*B*M*h := by
    change |((p 0).2-φ (p 0).1)/ν| ≤ _
    rw [abs_div,abs_of_pos νp,div_le_iff₀ νp]
    have tri := norm_sub_le_norm_sub_add_norm_sub (p 0).2 (φ x) (φ (p 0).1)
    simp only [Real.norm_eq_abs,abs_sub_comm (φ x)] at tri
    linarith only [tri,vertical,graphSec,base,show h*(B*(2*(M*ν)))+h*(B*(2*(M*ν))) = 4*B*M*h*ν by ring]
  have vdiff := sec v 0 (by linarith) (by rw [abs_zero]; linarith)
  rw [sub_zero] at vdiff
  obtain ⟨_,zeroLo,zeroHi⟩ := dj 0 (by rw [abs_zero]; linarith)
  have pos : 0 ≤ 1-(δ/8)*h := by linarith [hh.2]
  have tri := norm_le_norm_sub_add (N v) (N 0)
  change |N v| ≤ |N v-N 0|+|N 0| at tri
  nlinarith only [tri,vdiff,atZero,mul_le_mul_of_nonneg_left hv pos,mul_le_mul_of_nonneg_right inward hh.1]


/-- Coefficient of the divided flow's normal linearization at ν = 0.
The time direction is forward on the attracting collar and reversed on the repelling collar. -/
def reducedNormalSlope (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (x : ℝ) : ℝ :=
  w.sign * deriv φ x * (-deriv (fun y => (parts J 0 0 (x,y)).1) (φ x))

/-- The physical box, critical graph and tableau budgets used simultaneously
for the normal column and fixed-height base chart. -/
structure CollarChartBounds (Ω : Radii) (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H A d K η B W : ℝ) : Prop where
  field : FieldBox Ω ρ G d K η
  tolerance : 0 ≤ η ∧ η ≤ 1/128
  budget : 1 ≤ B
  width : 1 ≤ W
  region : U.stageRegion = ball 0 d
  room : 3*U.δ < d/2
  graph : ∀ J ∈ G, ∀ x, |x| ≤ 3*U.δ → |φ J x| ≤ d/4 ∧
    (parts J 0 0 (x,φ J x)).1 = 0 ∧ ContDiffAt ℝ ω (φ J) x ∧ |deriv (φ J) x-2*x| ≤ U.δ/8
  tables : ∀ (θ : F.Param) w, A06.RowBound (oriented (F.atParam θ) w).1 B ∧
    ∑ i, |(oriented (F.atParam θ) w).2.1 i| ≤ B
  detuning : ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1), |L| ≤ W
  radii : ∀ r ∈ Ioc 0 R, r^2 ≤ 1 ∧ r^2*(A+2) ≤ d/8 ∧ r^2*W ≤ d/8
  steps : H*B*K ≤ U.δ/16
  physical : U.graphRegion = ball 0 (d/2) ∧ U.driftLo = 1/16 ∧ U.driftHi = 1

/-- The local L22 inequality and a strictly inward normal strip for the
frozen compact classes. The two parameter cutoffs are independent, the
stage region is contained in Ω, and the base interval has room around each
closed collar. Every height up to the prescribed budget lies in the strip. -/
theorem uniform_normal_contraction_with_bounds (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ A > max 1 A₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, U.valid ∧ h₀ ≤ 1/4 ∧ κ = U.δ/8 ∧
      U.δ ≤ 1/8 ∧ 1 ≤ κ*A ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ w x, nearCollar U.δ w x → reducedNormalSlope J (φ J) w x ≤ -5*κ) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∃ d K η B W, CollarChartBounds Ω G F U φ r₀ h₀ A d K η B W) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 r₀ → ∀ h ∈ Icc 0 h₀,
        ∀ w x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
          normalCell (F.atParam θ) J (φ J) U.stageRegion (r^2) L h x A κ C w := by
  obtain ⟨W₀,w₀,window⟩ := response_window hn CW
  let W := W₀+1
  have w1 : 1 ≤ W := by dsimp [W]; linarith
  obtain ⟨B,b1,tableaux⟩ := A06.family_bounds F
  let η := 1/(128*B)
  have ηp : 0 < η := by dsimp [η]; positivity
  have ηB : B*η = 1/128 := by dsimp [η]; field_simp
  have ηsmall : η ≤ 1/128 := by linarith [mul_le_mul_of_nonneg_right b1 ηp.le]
  obtain ⟨d,K,box⟩ := field_box hΩ hn ηp
  have k1 := box.bound_one
  have dpos := box.radius_pos
  obtain ⟨δ,dp,room,d8,φ,graph⟩ := uniform_critical_slope hΩ hn box ηp.le ηsmall
  let κ := δ/8
  have κp : 0 < κ := by dsimp [κ]; positivity
  let M := K*W
  have Mp : 0 < M := by dsimp [M]; positivity
  let A := max 1 A₀+(4*B*M+1)/κ
  have large : max 1 A₀ < A := by
    dsimp [A]; exact lt_add_of_pos_right _ (by positivity)
  have A1 := (le_max_left 1 A₀).trans large.le
  have inward : 4*B*M+1 ≤ κ*A := by
    have p : 0 ≤ κ*max 1 A₀ := mul_nonneg κp.le ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left ..))
    dsimp [A]; rw [mul_add,show κ*((4*B*M+1)/κ) = 4*B*M+1 by field_simp]; linarith
  let R := min 1 (min (d/(8*(A+W+2))) (δ/(32*B*K)))
  have Rp : 0 < R := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have R1 : R ≤ 1 := min_le_left ..
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R) :
      r^2 ≤ 1 ∧ r^2*(A+2) ≤ d/8 ∧ r^2*W ≤ d/8 ∧ 2*B*K*r^2 ≤ δ/16 := by
    have r1 := hr.2.trans R1
    have r2 : r^2 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left r1 hr.1.le]
    have rR := r2.trans hr.2
    have a := (le_div_iff₀ (by positivity : 0 < 8*(A+W+2))).mp
      (rR.trans ((min_le_right ..).trans (min_le_left ..) : R ≤ d/(8*(A+W+2))))
    have b := (le_div_iff₀ (by positivity : 0 < 32*B*K)).mp
      (rR.trans ((min_le_right ..).trans (min_le_right ..) : R ≤ δ/(32*B*K)))
    refine ⟨r2.trans r1,?_,?_,?_⟩
    · nlinarith only [a,mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ W)]
    · nlinarith only [a,mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ A+2)]
    · linarith only [b,show r^2*(32*B*K) = 16*(2*B*K*r^2) by ring]
  let H := min (1/4) (min (δ/(16*B*K)) (1/(16*B^2*K^2)))
  have Hp : 0 < H := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let U : Uniform := ⟨δ,-W₀,W₀,A,1/16,1,ball 0 (d/2),ball 0 d⟩
  have params {r L : ℝ} (hr : r ∈ Ioc 0 R) (hL : |L| ≤ W) :
      r^2 ≤ d ∧ |r^2*L| ≤ d := by
    have budget := (radius hr).2.2.1
    have v := mul_le_mul_of_nonneg_left w1 (sq_nonneg r)
    refine ⟨by linarith,?_⟩
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hL (sq_nonneg r)).trans (by linarith)
  refine ⟨R,Rp,H,Hp,κ,κp,4*B*K,by positivity,A,large,U,φ,?_,min_le_left ..,rfl,d8,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨dp,by dsimp [U]; linarith,by dsimp [U]; linarith,by norm_num [U],by norm_num [U],
      isOpen_ball,isOpen_ball,ball_subset_ball (by linarith)⟩
  · linarith only [inward,mul_nonneg (by linarith : 0 ≤ 4*B) Mp.le]
  · intro J hJ
    obtain ⟨zero,g⟩ := graph J hJ
    have domain {x : ℝ} (hx : x ∈ Icc (-2*U.δ) (2*U.δ)) : |x| ≤ 3*δ := by
      obtain ⟨lo,hi⟩ := hx; exact abs_le.mpr ⟨by dsimp [U] at lo; linarith,by dsimp [U] at hi; linarith⟩
    refine ⟨zero,fun x hx => (g x (domain hx)).2.2.1.continuousAt.continuousWithinAt,?_⟩
    intro x hx
    obtain ⟨yb,eq,_,_⟩ := g x (domain hx)
    refine ⟨eq,?_⟩
    change (x,φ J x) ∈ ball 0 (d/2)
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨(domain hx).trans_lt room,yb.trans_lt (by linarith)⟩
  · intro J hJ w x hx
    obtain ⟨yb,_,_,slope⟩ := (graph J hJ).2 x (hx.1.trans (by dsimp [U]; linarith))
    let p : Plane := (x,φ J x)
    have pin : ‖p‖ < d := by
      rw [Prod.norm_def,max_lt_iff]
      exact ⟨hx.1.trans_lt (by dsimp [U]; linarith),yb.trans_lt (by linarith)⟩
    have zero : |(0:ℝ)| ≤ d := by simpa using dpos.le
    have reg := vector_analytic hn hJ (fun i => (box.contained _ (coords_le pin.le zero zero) i).trans (hΩ i).2)
    have line : DifferentiableAt ℝ (fun y : ℝ => (x,y)) (φ J x) := by fun_prop
    have dy := fast_vertical box ηp.le hJ pin zero zero
      ((reg.fst.differentiableAt (by decide)).comp (φ J x) line)
    let c := deriv (fun y => (parts J 0 0 (x,y)).1) (φ J x)
    change |1+c| ≤ η at dy
    have cy : 7/8 ≤ -c := by linarith [(abs_le.mp dy).2]
    have sign : w.sign*deriv (φ J) x ≤ -3*δ/4 := by
      obtain ⟨_,sx⟩ := hx
      cases w <;> dsimp [Wing.sign,U] at * <;> linarith [(abs_le.mp slope).1,(abs_le.mp slope).2]
    change w.sign*deriv (φ J) x * (-c) ≤ -5*(δ/8)
    nlinarith only [mul_le_mul_of_nonneg_right sign (by linarith : 0 ≤ -c),
      mul_le_mul_of_nonneg_left cy dp.le,dp.le]
  · exact fun J hJ r hr L h => abs_le.mp (window J hJ r ⟨hr.1,hr.2.trans R1⟩ L h)
  · intro r hr L hL p hp
    have l : |L| ≤ W := (abs_le.mpr hL : |L| ≤ W₀).trans (by dsimp [W]; linarith)
    exact box.contained _ (coords_le (by change p ∈ ball 0 d at hp; simpa using ball_subset_closedBall hp)
      ((abs_of_nonneg (sq_nonneg r)).trans_le (params hr l).1) (params hr l).2)
  · refine ⟨d,K,η,B,W,box,⟨ηp.le,ηsmall⟩,b1,w1,rfl,room,fun J hJ => (graph J hJ).2,?_,?_,
      fun r hr => ⟨(radius hr).1,(radius hr).2.1,(radius hr).2.2.1⟩,?_,⟨rfl,rfl,rfl⟩⟩
    · intro θ w
      obtain ⟨rows,inv,wt⟩ := tableaux θ
      obtain ⟨row,_,weights,_⟩ := oriented_bounds _ w (F.order θ.1 θ.2) rows inv wt
      exact ⟨row,weights⟩
    · rintro L ⟨lo,hi⟩
      dsimp [U] at lo hi
      exact abs_le.mpr ⟨by dsimp [W]; linarith,hi⟩
    · have b := (le_div_iff₀ (by positivity : 0 < 16*B*K)).mp
        ((min_le_right ..).trans (min_le_left ..) : H ≤ δ/(16*B*K))
      change H*B*K ≤ δ/16
      linarith only [b]
  · intro J hJ θ r hr h hh w x hx L hL
    let ν := r^2
    have νp : 0 < ν := sq_pos_of_pos hr.1
    have ra := radius hr
    have l : |L| ≤ W := by
      obtain ⟨lo,hi⟩ := hL; dsimp [U] at lo hi
      exact abs_le.mpr ⟨by dsimp [W]; linarith,hi⟩
    have pars := params hr l
    have slice := field_slice hΩ hn box ηp.le hJ ⟨νp.le,ra.1⟩ pars.1 pars.2
    obtain ⟨rows,inv,wt⟩ := tableaux θ
    obtain ⟨row,_,weights,order⟩ := oriented_bounds _ w (F.order θ.1 θ.2) rows inv wt
    have stay := (le_div_iff₀ (by positivity : 0 < 16*B*K)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_left ..) : H ≤ δ/(16*B*K)))
    have acc := (le_div_iff₀ (by positivity : 0 < 16*B^2*K^2)).mp
      (hh.2.trans ((min_le_right ..).trans (min_le_right ..) : H ≤ 1/(16*B^2*K^2)))
    obtain ⟨_,g⟩ := graph J hJ
    have xb : |x| ≤ 3*δ := hx.1.trans (by linarith)
    obtain ⟨yb,eq,_,_⟩ := g x xb
    let p : Plane := (x,φ J x)
    have pd : ‖p‖ ≤ d := norm_prod_le_iff.mpr ⟨xb.trans (by linarith),yb.trans (by linarith)⟩
    have pin := coords_le pd ((abs_of_pos νp).trans_le pars.1) pars.2
    have pzero := coords_le (ε := 0) (lam := 0) pd (by simpa using dpos.le) (by simpa using dpos.le)
    have diff : ‖coords p ν (ν*L)-coords p 0 0‖ ≤ ν*W := by
      rw [coords_sub,sub_self,sub_zero,sub_zero]
      apply coords_le
      · simp; positivity
      · rw [abs_of_pos νp]; nlinarith only [mul_le_mul_of_nonneg_left w1 νp.le]
      · rw [abs_mul,abs_of_pos νp]; exact mul_le_mul_of_nonneg_left l νp.le
    have speed : ‖vector J ν (ν*L) p‖ ≤ M*ν := by
      have f := (norm_fst_le _).trans ((box.lipschitz J hJ _ _ _ _ _ _ pin pzero).trans
        (mul_le_mul_of_nonneg_left diff (by linarith)))
      change |(parts J ν (ν*L) p).1-(parts J 0 0 (x,φ J x)).1| ≤ _ at f
      rw [eq,sub_zero] at f
      refine norm_prod_le_iff.mpr ⟨f.trans_eq (by dsimp [M]; ring),?_⟩
      change |ν*_| ≤ _
      rw [abs_mul,abs_of_pos νp]
      have b := (norm_snd_le _).trans (box.bounded J hJ _ _ _ pin)
      apply (mul_le_mul_of_nonneg_left b νp.le).trans
      dsimp [M]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w1 (by linarith : 0 ≤ K)) νp.le]
    exact normal_cell w dp d8 room b1 k1 ηp.le νp (by linarith only [ηB])
      ⟨hh.1,hh.2.trans (min_le_left ..)⟩ (by linarith only [stay]) (by linarith only [acc])
      ra.2.2.2 A1 ra.2.1 hx (fun z hz => ⟨(g z hz).1,(g z hz).2.2⟩)
      slice row weights order.2.1 Mp.le speed inward

/-- The local L22 inequality and a strictly inward normal strip for the
frozen compact classes. The two parameter cutoffs are independent, the
stage region is contained in Ω, and the base interval has room around each
closed collar. Every height up to the prescribed budget lies in the strip. -/
theorem uniform_normal_contraction (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ A > max 1 A₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, U.valid ∧ h₀ ≤ 1/4 ∧ κ = U.δ/8 ∧
      U.δ ≤ 1/8 ∧ 1 ≤ κ*A ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ w x, nearCollar U.δ w x → reducedNormalSlope J (φ J) w x ≤ -5*κ) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 r₀ → ∀ h ∈ Icc 0 h₀,
        ∀ w x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
          normalCell (F.atParam θ) J (φ J) U.stageRegion (r^2) L h x A κ C w := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,A,ap,U,φ,v,h4,ke,d8,ka,g,neg,win,dom,_,cells⟩ :=
    uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  exact ⟨R,rp,H,hp,κ,kp,C,cp,A,ap,U,φ,v,h4,ke,d8,ka,g,neg,win,dom,cells⟩

end
end RKPilot.SmallStep.CompactFold
