module
public import RKPilot.GeneralTableau.Field
public import RKPilot.GeneralTableau.StageMap

/-! The value estimates in (S2.9) and (S2.13) for the compact classes
of Theorem A, using the forward tableau and its adjoint at negative step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical
open scoped Topology NNReal ContDiff
noncomputable section

variable {Ω ρ : Radii} {G : Set (Data ρ)}

private theorem coords_fixed (p q : Plane) (ε lam : ℝ) :
    ‖coords p ε lam - coords q ε lam‖ ≤ ‖p-q‖ := by
  rw [coords_sub,sub_self,sub_self]
  exact coords_le le_rfl (by simp) (by simp)

private theorem response_window (hn : normalized G) (width : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ J ∈ G, ∀ r ∈ Ioc (0:ℝ) 1, ∀ L,
      |L-center J| ≤ width*r → |L| ≤ W := by
  obtain ⟨c,hc,hden⟩ := hn.2.2.1
  have cc : ContinuousOn (fun J : Data ρ => |center J|) G := by
    unfold center
    apply ContinuousOn.abs
    apply ContinuousOn.div <;> try fun_prop
    intro J hJ
    exact mul_ne_zero (by norm_num) (ne_of_gt (hc.trans_le (hden J hJ)))
  obtain ⟨b,hb⟩ := hn.2.1.bddAbove_image cc
  refine ⟨max 1 (b+|width|),le_max_left ..,?_⟩
  intro J hJ r hr L h
  have hw : width*r ≤ |width| * 1 := mul_le_mul (le_abs_self _) hr.2 hr.1.le (abs_nonneg _)
  exact (norm_le_norm_sub_add L (center J)).trans
    ((add_le_add (h.trans hw) (hb (mem_image_of_mem _ hJ))).trans (by rw [mul_one,add_comm]; exact le_max_right ..))

private theorem critical_interval {d K η : ℝ} (box : FieldBox Ω ρ G d K η)
    (half : η ≤ 1/2) :
    ∃ a > (0:ℝ), a ≤ d ∧ ∃ φ : Data ρ → ℝ → ℝ, ∀ J ∈ G,
      φ J 0 = 0 ∧ LipschitzOnWith ⟨2*K,by linarith [box.bound_one]⟩ (φ J) (Icc (-a) a) ∧
      ∀ x, |x| ≤ a → |φ J x| ≤ d/4 ∧ (parts J 0 0 (x,φ J x)).1 = 0 := by
  let a := d/(8*K)
  have kd := box.bound_one
  have dp := box.radius_pos
  have ap : 0 < a := by dsimp [a]; positivity
  have ak : a*K = d/8 := by dsimp [a]; field_simp
  have ad : a ≤ d := by nlinarith [mul_le_mul_of_nonneg_left kd ap.le]
  suffices single : ∀ J ∈ G, ∃ g : ℝ → ℝ, g 0 = 0 ∧
      LipschitzOnWith ⟨2*K,by linarith⟩ g (Icc (-a) a) ∧
      ∀ x, |x| ≤ a → |g x| ≤ d/4 ∧ (parts J 0 0 (x,g x)).1 = 0 by
    classical
    refine ⟨a,ap,ad,fun J => if h : J ∈ G then (single J h).choose else 0,?_⟩
    intro J hJ
    simpa [hJ] using (single J hJ).choose_spec
  intro J hJ
  let f := fun (x y : ℝ) => y+(parts J 0 0 (x,y)).1
  let I := Icc (-a) a
  have adm {x y : ℝ} (hx : x ∈ I) (hy : |y| ≤ d) : ‖coords (x,y) 0 0‖ ≤ d :=
    coords_le (norm_prod_le_iff.mpr ⟨(abs_le.mpr hx).trans ad,hy⟩) (by simpa using dp.le) (by simpa using dp.le)
  have ver (x : ℝ) (hx : x ∈ I) (y v : ℝ) (hy : |y| ≤ d) (hv : |v| ≤ d) :
      |f x y-f x v| ≤ (1/2)*|y-v| := by
    have c := box.transverse J hJ (x,y) (x,v) 0 0 0 0 rfl (adm hx hy) (adm hx hv)
    have b : ‖(x,y)-(x,v)‖ ≤ |y-v| := norm_prod_le_iff.mpr ⟨by simp, le_rfl⟩
    exact c.trans (mul_le_mul half ((coords_fixed ..).trans b) (norm_nonneg _) (by norm_num))
  have hor (x : ℝ) (hx : x ∈ I) (w : ℝ) (hw : w ∈ I) (y : ℝ) (hy : |y| ≤ d) :
      |f x y-f w y| ≤ K*|x-w| := by
    have c := box.lipschitz J hJ _ _ 0 0 0 0 (adm hx hy) (adm hw hy)
    have b : ‖(x,y)-(w,y)‖ ≤ |x-w| := norm_prod_le_iff.mpr ⟨le_rfl,by simp⟩
    dsimp [f]
    rw [add_sub_add_left_eq_sub]
    exact ((norm_fst_le _).trans c).trans (mul_le_mul_of_nonneg_left ((coords_fixed ..).trans b) (by linarith))
  have oz : (0:ℝ) ∈ I := abs_le.mp (by simpa using ap.le)
  have fz : f 0 0 = 0 := by simp [f,box.origin J hJ]
  have base (x : ℝ) (hx : x ∈ I) : |f x 0| ≤ K*a := by
    have b := hor x hx 0 oz 0 (by simpa using dp.le)
    rw [fz,sub_zero,sub_zero] at b
    exact b.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by linarith))
  obtain ⟨g,lip,hs⟩ := ball_selection I f dp.le (by linarith : 0 ≤ K)
    (fun x hx y hy => by
      have h := ver x hx y 0 hy (by simpa using dp.le)
      have tri := norm_le_norm_sub_add (f x y) (f x 0)
      change |f x y| ≤ |f x y-f x 0| + |f x 0| at tri
      change |y| ≤ d at hy
      change |f x y| ≤ d
      rw [sub_zero] at h
      nlinarith [base x hx])
    ver hor
  refine ⟨g,?_,lip,?_⟩
  · have trial := (hs 0 oz).2.2 0 (by simpa using dp.le)
    simpa [fz] using trial
  · intro x hx
    have sel := hs x (abs_le.mp hx)
    have trial := sel.2.2 0 (by simpa using dp.le)
    change |g x-0| ≤ 2*|f x 0-0| at trial
    simp only [sub_zero] at trial
    exact ⟨by nlinarith [base x (abs_le.mp hx)], by have := sel.2.1; dsimp [f] at this; linarith⟩

/-- The table and time orientation used on each side in Lemma S2.1. -/
def oriented {n : ℕ} (T : Table n) : Wing → Table n
  | .attracting => T
  | .repelling => inverseTable T

private theorem twice_inverse {n : ℕ} (T : Table n) : inverseTable (inverseTable T) = T := by
  ext <;> simp [inverseTable]

private theorem oriented_bounds {n : ℕ} (T : Table n) {B : ℝ} (w : Wing) (ord : orderTwo T)
    (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) :
    A06.RowBound (oriented T w).1 B ∧ A06.RowBound (inverseTable (oriented T w)).1 B ∧
      (∑ i, |(oriented T w).2.1 i|) ≤ B ∧ orderTwo (oriented T w) := by
  cases w with
  | attracting => exact ⟨row,inv,wt,ord⟩
  | repelling => exact ⟨inv,by simpa only [oriented,twice_inverse] using row,wt,(Cubic.inverse_coordinates ord).1⟩

/-- Actual affine RK stages and output in the critical graph's divided height.
Both continued branch predicates refer to the fixed physical stage region. -/
def collarCell {n : ℕ} (T : Table n) (V : Plane → Plane) (D : Set Plane)
    (φ : ℝ → ℝ) (r h x v C : ℝ) (w : Wing) : Prop :=
  let q : Plane := (x,φ x+r^2*v)
  let Tq := oriented T w
  let height := fun p : Plane => (p.2-φ p.1)/r^2
  ∃ S : ℝ → Fin n → Plane, ContinuousOn S (Icc 0 h) ∧ (∀ i, S 0 i = q) ∧
    ∀ t ∈ Icc 0 h, let τ := w.sign*t; let out := stepOutput Tq.2.1 V τ q (S t)
      Stages Tq.1 V τ q (S t) ∧ stageGerm Tq V D τ q (S t) ∧
      (∀ i, S t i ∈ D ∧ |(S t i).1-x| ≤ C*t*r^2 ∧ |height (S t i)-v| ≤ C*t) ∧
      (∀ p, branch Tq V D w.sign t q p ↔ p = out) ∧
      (∀ p, branch (inverseTable Tq) V D (-w.sign) t out p ↔ p = q) ∧
      |out.1-x| ≤ C*t*r^2 ∧ |height out-v| ≤ C*t ∧
      ‖out-q-τ • V q‖ ≤ C*t^2*r^2 ∧
      (∀ u p, branch Tq V D w.sign t (x,φ x+r^2*u) p → |out.1-p.1| ≤ C*t*r^2*|v-u|) ∧
      (v ∈ Icc (-3/4) (-1/4) → t*r^2/16 ≤ w.sign*(out.1-x) ∧ w.sign*(out.1-x) ≤ t*r^2)

private theorem divided_distance {φ : ℝ → ℝ} {a K r x v : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (lip : LipschitzOnWith ⟨2*K,by positivity⟩ φ (Icc (-a) a))
    (hx : |x| ≤ a) {p : Plane} (hp : |p.1| ≤ a) :
    |(p.2-φ p.1)/r^2-v| ≤ (1+2*K)*‖p-(x,φ x+r^2*v)‖/r^2 := by
  let q : Plane := (x,φ x+r^2*v)
  have dx : |p.1-x| ≤ ‖p-q‖ := norm_fst_le (p-q)
  have dy : |p.2-q.2| ≤ ‖p-q‖ := norm_snd_le (p-q)
  have hφ := lip.dist_le_mul p.1 (abs_le.mp hp) x (abs_le.mp hx)
  change |φ p.1-φ x| ≤ 2*K*|p.1-x| at hφ
  rw [show (p.2-φ p.1)/r^2-v = ((p.2-q.2)-(φ p.1-φ x))/r^2 by dsimp [q]; field_simp; ring,
    abs_div,abs_of_pos (sq_pos_of_pos hr)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (abs_sub ..).trans (by nlinarith only [dy,hφ,mul_le_mul_of_nonneg_left dx (by positivity : 0 ≤ 2*K)])

private def cellConstant (B K P : ℝ) :=
  (1+2*K)*(2*B*P+P+1) + 2*B^2*K*P+1

private theorem cell_of_stage_path {n : ℕ} (T : Table n) (w : Wing) (V : Plane → Plane)
    (φ : ℝ → ℝ) {a d H B K P r h x v : ℝ}
    (ap : 0 < a) (ad : a ≤ d) (d1 : d ≤ 1) (b1 : 1 ≤ B) (k1 : 1 ≤ K) (p1 : 1 ≤ P)
    (hr : 0 < r) (hh : h ∈ Ioc 0 H) (stay : H*B*K ≤ a/8) (acc : (2*B^2*K*P)*H ≤ 1/16)
    (row : A06.RowBound (oriented T w).1 B) (inv : A06.RowBound (inverseTable (oriented T w)).1 B)
    (wt : ∑ i, |(oriented T w).2.1 i| ≤ B) (ord : orderTwo (oriented T w))
    (bound : ∀ z, ‖z‖ ≤ d → ‖V z‖ ≤ K)
    (lip : ∀ z z', ‖z‖ ≤ d → ‖z'‖ ≤ d → ‖V z-V z'‖ ≤ K*‖z-z'‖)
    (reg : ∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω V z)
    (graphLip : LipschitzOnWith ⟨2*K,by positivity⟩ φ (Icc (-a) a))
    (hx : |x| ≤ a/4) (start : ‖((x,φ x+r^2*v) : Plane)‖ ≤ 3*d/8)
    (speed : ‖V (x,φ x+r^2*v)‖ ≤ P*r^2) (fast : |(V (x,φ x+r^2*v)).1+r^2*v| ≤ r^2/8) :
    collarCell T V (ball 0 d) φ r h x v (cellConstant B K P) w := by
  let q : Plane := (x,φ x+r^2*v)
  let Tq := oriented T w
  let E := 2*B^2*K*P
  let M := 2*B*P+P+1
  let C := cellConstant B K P
  have bp : 0 ≤ B := by linarith
  have kp : 0 ≤ K := by linarith
  have pp : 0 ≤ P := by linarith
  have ep : 0 ≤ E := by dsimp [E]; positivity
  have mp : 0 ≤ M := by dsimp [M]; positivity
  have cover : (1+2*K)*M ≤ C := by
    change (1+2*K)*M ≤ (1+2*K)*M+E+1
    linarith only [ep]
  have ec : E ≤ C := by
    change E ≤ (1+2*K)*M+E+1
    linarith [mul_nonneg (by positivity : 0 ≤ 1+2*K) mp]
  have mq : M ≤ C := by nlinarith only [cover,mul_nonneg kp mp]
  have bm : B ≤ M := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left p1 bp]
  have bk : 2*B*K ≤ C := by nlinarith only [cover,mp,mul_le_mul_of_nonneg_right bm kp]
  have qd : ‖q‖ ≤ d/2 := by change ‖q‖ ≤ 3*d/8 at start; linarith
  have σ : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have Hpos := hh.1.trans_le hh.2
  have solve (A : Table n) (rows : A06.RowBound A.1 B) (z : Plane) (hz : ‖z‖ ≤ d/2) :=
    stage_path A V (ap.trans_le ad) Hpos.le b1 k1 rows (by linarith) (by linarith) bound lip z hz
  obtain ⟨s⟩ := solve Tq row q qd
  have time (t : ℝ) (ht : t ∈ Icc 0 h) : |w.sign*t| = t := by rw [abs_mul,σ,one_mul,abs_of_nonneg ht.1]
  have horizon (t : ℝ) (ht : t ∈ Icc 0 h) : |w.sign*t| ≤ H := (time t ht).le.trans (ht.2.trans hh.2)
  refine ⟨fun t => s.stages (w.sign*t), s.continuous.comp (by fun_prop) (fun t ht => abs_le.mp (horizon t ht)),
    fun i => by simpa using s.rows (w.sign*0) (horizon 0 ⟨le_rfl,hh.1.le⟩) i,?_⟩
  intro t ht
  let τ := w.sign*t
  let out := s.out τ
  have habs : |τ| = t := time _ ht
  have t0 : 0 ≤ t := ht.1
  have htH : t ≤ H := ht.2.trans hh.2
  have htτ : |τ| ≤ H := horizon t ht
  have Et : E*t ≤ 1/16 := (mul_le_mul_of_nonneg_left htH ep).trans acc
  have err := s.output_error htτ (qd.trans (by linarith)) kp bp wt ord.2.1 lip
  rw [show τ^2 = t^2 by rw [← sq_abs τ,habs]] at err
  have rem : ‖out-q-τ • V q‖ ≤ E*t^2*r^2 := err.trans (by
    calc
      _ ≤ 2*B^2*K*t^2*(P*r^2) := mul_le_mul_of_nonneg_left speed (by positivity)
      _ = _ := by dsimp [E]; ring)
  have rate : E*t^2*r^2 ≤ (1/16)*(t*r^2) := by
    have := mul_le_mul_of_nonneg_right Et (mul_nonneg ht.1 (sq_nonneg r))
    linarith only [this]
  have first : ‖τ • V q‖ ≤ P*(t*r^2) := by
    rw [norm_smul,Real.norm_eq_abs,habs]
    linarith only [mul_le_mul_of_nonneg_left speed ht.1]
  have travel : ‖out-q‖ ≤ M*t*r^2 := by
    have tri := norm_le_norm_sub_add (out-q) (τ • V q)
    have m : P+1/16 ≤ M := by dsimp [M]; nlinarith [mul_nonneg bp pp]
    nlinarith only [tri,first,rem,rate,mul_le_mul_of_nonneg_right m (mul_nonneg ht.1 (sq_nonneg r))]
  have coarse : ‖out-q‖ ≤ a/8 := by
    have b := s.output_bound htτ kp wt bound
    change ‖out-q‖ ≤ |τ| * (B*K) at b
    rw [habs] at b
    exact b.trans ((mul_le_mul_of_nonneg_right htH (mul_nonneg bp kp)).trans (by linarith only [stay]))
  have inside (z : Plane) (step : ‖z-q‖ ≤ a/4) : |z.1| ≤ a := by
    have dx : |z.1-x| ≤ ‖z-q‖ := norm_fst_le (z-q)
    have tri : |z.1| ≤ |z.1-x| + |x| := norm_le_norm_sub_add z.1 x
    linarith
  have distances (z : Plane) (near : |z.1| ≤ a) (step : ‖z-q‖ ≤ M*t*r^2) :
      |z.1-x| ≤ C*t*r^2 ∧ |(z.2-φ z.1)/r^2-v| ≤ C*t := by
    have mx : M*t*r^2 ≤ C*t*r^2 := by gcongr
    refine ⟨(norm_fst_le (z-q)).trans (step.trans mx),?_⟩
    apply (divided_distance hr kp graphLip (hx.trans (by linarith)) near).trans
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    calc
      _ ≤ (1+2*K)*(M*t*r^2) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = ((1+2*K)*M)*t*r^2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨u⟩ := solve (inverseTable Tq) inv out (by
    have tri := norm_le_norm_sub_add out q
    change ‖q‖ ≤ 3*d/8 at start
    linarith)
  have back := s.reverse σ ht.1 htH u
  have negσ : |-w.sign| = 1 := by simpa using σ
  have dest := (u.branch_iff negσ ht.1 htH q).mp back
  obtain ⟨ox,ov⟩ := distances out (inside out (coarse.trans (by linarith))) travel
  have small : |τ| * B*K ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htτ bp) kp).trans (by linarith)
  have germ := stage_germ (s.inside _ htτ) (s.rows _ htτ) kp row lip small
    (fun i => reg _ ((norm_le_pi_norm _ i).trans (s.inside _ htτ).le))
  refine ⟨s.rows _ htτ,germ,?_,s.branch_iff σ ht.1 htH,fun p => (u.branch_iff negσ ht.1 htH p).trans (by rw [← dest]),
    ox,ov,rem.trans (by gcongr),?_,?_⟩
  · intro i
    let z := s.stages τ i
    have b : ‖z-q‖ ≤ 2*B*t*‖V q‖ := habs ▸ s.travel τ htτ i
    have quick : ‖z-q‖ ≤ a/4 := b.trans (by
      have bv := bound q (qd.trans (by linarith))
      calc
        _ ≤ 2*B*H*K := by gcongr
        _ ≤ _ := by linarith only [stay])
    have zstep : ‖z-q‖ ≤ M*t*r^2 := b.trans (by
      calc
        _ ≤ 2*B*t*(P*r^2) := by gcongr
        _ = (2*B*P)*t*r^2 := by ring
        _ ≤ _ := by gcongr; dsimp [M]; linarith)
    exact ⟨by rw [mem_ball,dist_zero_right]; exact (norm_le_pi_norm _ i).trans_lt (s.inside _ htτ),
      distances z (inside z quick) zstep⟩
  · rintro v' p ⟨S,_,_,spec,rfl⟩
    let q' : Plane := (x,φ x+r^2*v')
    let y := stepOutput Tq.2.1 V τ q' (S t)
    obtain ⟨rr,inD,_⟩ := spec t ⟨t0,le_rfl⟩
    have inBox : ‖S t‖ ≤ d := (pi_norm_le_iff_of_nonneg (ap.le.trans ad)).2 fun i => by
      simpa using ball_subset_closedBall (inD i)
    have sec := increment_secant (s.inside _ htτ).le inBox (s.rows _ htτ) rr kp row wt lip small
    have heights : ‖q-q'‖ = r^2*|v-v'| := by
      simp [q,q',Prod.norm_def,← mul_sub]
      positivity
    change ‖(out-q)-(y-q')‖ ≤ 2*|τ| * B*K*‖q-q'‖ at sec
    rw [heights,habs] at sec
    have dx := norm_fst_le ((out-q)-(y-q'))
    change |(out.1-x)-(y.1-x)| ≤ _ at dx
    rw [sub_sub_sub_cancel_right] at dx
    apply (dx.trans sec).trans
    calc
      _ = (2*B*K)*t*r^2*|v-v'| := by ring
      _ ≤ _ := by gcongr
  · intro hv
    have dx : |out.1-x-τ*(V q).1| ≤ (1/16)*(t*r^2) :=
      (norm_fst_le (out-q-τ • V q)).trans (rem.trans rate)
    change |(V q).1+r^2*v| ≤ r^2/8 at fast
    have fv := abs_le.mp fast
    have speedLo : r^2/8 ≤ (V q).1 := by nlinarith only [fv.1,mul_le_mul_of_nonneg_left hv.2 (sq_nonneg r)]
    have speedHi : (V q).1 ≤ 7*r^2/8 := by nlinarith only [fv.2,mul_le_mul_of_nonneg_left hv.1 (sq_nonneg r)]
    have lo := mul_le_mul_of_nonneg_left speedLo ht.1
    have hi := mul_le_mul_of_nonneg_left speedHi ht.1
    have dx' := abs_le.mp dx
    change t*r^2/16 ≤ w.sign*(out.1-x) ∧ w.sign*(out.1-x) ≤ t*r^2
    cases w <;> dsimp [Wing.sign,τ] at dx' ⊢ <;> constructor <;> linarith only [dx'.1,dx'.2,lo,hi]

/-- Value part of Lemma S2.1 on a fixed collar strip of any prescribed divided
height. Both independent step endpoints, every substep, both tableaux, and the
whole fixed L-window are included. The graph is constructed from the data. -/
theorem uniform_tableau_collar (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A : ℝ) (hA : 1 ≤ A) :
    ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      U.valid ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r h, rect r₀ h₀ r h →
        ∀ L ∈ Icc U.Llo U.Lhi, let V := vector J (r^2) (r^2*L); let T := F.atParam θ
          (∀ p ∈ U.graphRegion, (∃! out, branch T V U.stageRegion 1 h p out) ∧
            (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h p pre)) ∧
          ∀ x ∈ Icc (-2*U.δ) (2*U.δ), ∀ v, |v| ≤ A →
            (x,φ J x+r^2*v) ∈ U.graphRegion ∧
            ∀ w, collarCell T V U.stageRegion (φ J) r h x v C w := by
  obtain ⟨W₀,hW₀,window⟩ := response_window hn CW
  let W := max W₀ A
  have w1 : 1 ≤ W := hW₀.trans (le_max_left ..)
  have aw : A ≤ W := le_max_right ..
  have wp : 0 < W := by linarith
  let η := 1/(8*W)
  have ηp : 0 < η := by dsimp [η]; positivity
  have ηw : η*W = 1/8 := by dsimp [η]; field_simp
  have half : η ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left w1 ηp.le]
  obtain ⟨d,K,box⟩ := field_box hΩ hn ηp
  have dp := box.radius_pos
  have d1 := box.radius_le_one
  have k1 := box.bound_one
  obtain ⟨a,ap,ad,φ,graph⟩ := critical_interval box half
  obtain ⟨B,b1,tableaux⟩ := A06.family_bounds F
  let P := K+A+1
  have p1 : 1 ≤ P := by dsimp [P]; linarith
  let E := 2*B^2*K*P
  have ep : 0 < E := by dsimp [E]; positivity
  let H := min (a/(8*B*K)) (1/(16*E))
  have Hp : 0 < H := lt_min (by positivity) (by positivity)
  have stay : H*B*K ≤ a/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*B*K)).mp (min_le_left (a/(8*B*K)) (1/(16*E)))
    change min _ _ *B*K ≤ _
    linarith only [b]
  have acc : E*H ≤ 1/16 := by
    have b := (le_div_iff₀ (by positivity : 0 < 16*E)).mp (min_le_right (a/(8*B*K)) (1/(16*E)))
    change E*min _ _ ≤ _
    linarith only [b]
  let R := min 1 (d/(8*W))
  have Rp : 0 < R := lt_min zero_lt_one (by positivity)
  have R1 : R ≤ 1 := min_le_left ..
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R) : r^2 ≤ 1 ∧ r^2*W ≤ d/8 := by
    have r1 := hr.2.trans R1
    have r2 : r^2 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left r1 hr.1.le]
    have b := (le_div_iff₀ (by positivity : 0 < 8*W)).mp (hr.2.trans (min_le_right ..))
    exact ⟨r2.trans r1,by nlinarith [mul_le_mul_of_nonneg_right r2 wp.le]⟩
  let U : Uniform := ⟨a/8,-W,W,A,1/16,1,ball 0 (d/2),ball 0 d⟩
  have domain {r L : ℝ} (hr : r ∈ Ioc 0 R) (hL : L ∈ Icc U.Llo U.Lhi)
      {z : Plane} (hz : ‖z‖ ≤ d) : ‖coords z (r^2) (r^2*L)‖ ≤ d := by
    have room := (radius hr).2
    have e : r^2 ≤ r^2*W := by nlinarith [mul_le_mul_of_nonneg_left w1 (sq_nonneg r)]
    apply coords_le hz
    · rw [abs_of_nonneg (sq_nonneg r)]; linarith
    · rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hL) (sq_nonneg r)).trans (by linarith)
  have xbound {x : ℝ} (hx : x ∈ Icc (-2*U.δ) (2*U.δ)) : |x| ≤ a/4 := by
    change -(2:ℝ)*(a/8) ≤ x ∧ x ≤ 2*(a/8) at hx
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨R,Rp,H,Hp,cellConstant B K P,by unfold cellConstant; positivity,U,φ,?_,rfl,rfl,?_,?_,?_,?_⟩
  · exact ⟨by dsimp [U]; positivity, by dsimp [U]; linarith, by dsimp [U]; linarith,
      by norm_num [U], by norm_num [U],isOpen_ball,isOpen_ball,ball_subset_ball (by linarith)⟩
  · intro r hr L hL z hz
    exact box.contained _ (domain hr hL (by change z ∈ ball 0 d at hz; simpa using (ball_subset_closedBall hz)))
  · intro J hJ
    obtain ⟨zero,lipschitz,spec⟩ := graph J hJ
    have sub : Icc (-2*U.δ) (2*U.δ) ⊆ Icc (-a) a :=
      fun x hx => abs_le.mp ((xbound hx).trans (by linarith))
    refine ⟨zero,lipschitz.continuousOn.mono sub,?_⟩
    intro x hx
    obtain ⟨hy,eq⟩ := spec x (abs_le.mpr (sub hx))
    refine ⟨eq,?_⟩
    change (x,φ J x) ∈ ball 0 (d/2)
    rw [mem_ball,dist_zero_right]
    exact (norm_prod_le_iff.mpr (show |x| ≤ d/4 ∧ |φ J x| ≤ d/4 from
      ⟨(xbound hx).trans (by linarith),hy⟩)).trans_lt (by linarith)
  · intro J hJ r hr L hL
    exact abs_le.mp ((window J hJ r ⟨hr.1,hr.2.trans R1⟩ L hL).trans (le_max_left ..))
  · intro J hJ θ r h rect' L hL
    obtain ⟨hr,hh⟩ := rect'
    let ε := r^2
    let V := vector J ε (ε*L)
    have en : 0 ≤ ε := sq_nonneg r
    have e1 : ε ≤ 1 := (radius hr).1
    have bound (z : Plane) (hz : ‖z‖ ≤ d) : ‖V z‖ ≤ K := by
      obtain ⟨f,g⟩ := norm_prod_le_iff.mp (box.bounded J hJ _ _ _ (domain hr hL hz))
      refine norm_prod_le_iff.mpr ⟨f,?_⟩
      change |ε*_| ≤ K
      rw [abs_mul,abs_of_nonneg en]
      exact (mul_le_mul e1 g (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
    have lip (z z' : Plane) (hz : ‖z‖ ≤ d) (hz' : ‖z'‖ ≤ d) : ‖V z-V z'‖ ≤ K*‖z-z'‖ := by
      have b := (box.lipschitz J hJ z z' _ _ _ _ (domain hr hL hz) (domain hr hL hz')).trans
        (mul_le_mul_of_nonneg_left (coords_fixed ..) (by linarith))
      obtain ⟨f,g⟩ := norm_prod_le_iff.mp b
      refine norm_prod_le_iff.mpr ⟨f,?_⟩
      change |ε*(parts J ε (ε*L) z).2-ε*(parts J ε (ε*L) z').2| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg en]
      exact (mul_le_mul e1 g (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    let T := F.atParam θ
    obtain ⟨row,inv,wt⟩ := tableaux θ
    constructor
    · intro z hz
      have hq : ‖z‖ ≤ d/2 := by change z ∈ ball 0 (d/2) at hz; simpa using ball_subset_closedBall hz
      have unique (D : Table (F.stages θ.1)) (rows : A06.RowBound D.1 B) (σ : ℝ) (hs : |σ| = 1) :
          ∃! p, branch D V (ball 0 d) σ h z p := by
        obtain ⟨s⟩ := stage_path D V dp Hp.le b1 k1 rows (by linarith) (by linarith) bound lip z hq
        refine ⟨s.out (σ*h),(s.branch_iff hs hh.1.le hh.2 _).2 rfl,?_⟩
        exact fun p hp => (s.branch_iff hs hh.1.le hh.2 p).1 hp
      exact ⟨unique T row 1 (by norm_num),unique (inverseTable T) inv (-1) (by norm_num)⟩
    · intro x hx v hv
      have xa := xbound hx
      obtain ⟨_,gLip,crit⟩ := graph J hJ
      obtain ⟨ybound,zero⟩ := crit x (xa.trans (by linarith))
      let q : Plane := (x,φ J x+ε*v)
      let base : Plane := (x,φ J x)
      have dv : |ε*v| ≤ ε*W := by
        rw [abs_mul,abs_of_nonneg en]
        exact mul_le_mul_of_nonneg_left (hv.trans aw) en
      have start : ‖q‖ ≤ 3*d/8 := by
        apply norm_prod_le_iff.mpr
        refine ⟨xa.trans (by linarith), (abs_add_le ..).trans ?_⟩
        linarith only [ybound,dv,(radius hr).2]
      have bd : ‖coords base 0 0‖ ≤ d := coords_le (norm_prod_le_iff.mpr ⟨xa.trans (by linarith),ybound.trans (by linarith)⟩)
        (by simpa using dp.le) (by simpa using dp.le)
      have qd : ‖coords q ε (ε*L)‖ ≤ d := domain hr hL (start.trans (by linarith))
      have dist : ‖coords q ε (ε*L)-coords base 0 0‖ ≤ ε*W := by
        rw [coords_sub,sub_zero,sub_zero]
        apply coords_le
        · exact norm_prod_le_iff.mpr ⟨by simp [q,base,mul_nonneg en wp.le],by simpa [q,base] using dv⟩
        · rw [abs_of_nonneg en]
          nlinarith only [mul_le_mul_of_nonneg_left w1 en]
        · rw [abs_mul,abs_of_nonneg en]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hL) en
      have pert := (box.transverse J hJ q base ε 0 (ε*L) 0 rfl qd bd).trans
        (mul_le_mul_of_nonneg_left dist ηp.le)
      have fast : |(V q).1+ε*v| ≤ ε/8 := by
        change |(φ J x+ε*v+(V q).1)-(φ J x+(parts J 0 0 (x,φ J x)).1)| ≤ _ at pert
        rw [zero,add_zero,show φ J x+ε*v+(V q).1-φ J x = (V q).1+ε*v by ring] at pert
        calc
          _ ≤ η*(ε*W) := pert
          _ = ε*(η*W) := by ring
          _ = _ := by rw [ηw]; ring
      have speed : ‖V q‖ ≤ P*ε := by
        apply norm_prod_le_iff.mpr
        constructor
        · have b : |(V q).1| ≤ |(V q).1+ε*v| + |ε*v| := by
            simpa using norm_sub_le_norm_add (V q).1 (ε*v)
          rw [abs_mul,abs_of_nonneg en] at b
          dsimp [P]
          nlinarith only [b,fast,mul_le_mul_of_nonneg_left hv en,mul_le_mul_of_nonneg_right k1 en,en]
        · have g := (norm_snd_le _).trans (box.bounded J hJ _ _ _ qd)
          change |ε*(parts J ε (ε*L) q).2| ≤ _
          rw [abs_mul,abs_of_nonneg en]
          exact (mul_le_mul_of_nonneg_left g en).trans (by dsimp [P]; nlinarith [mul_nonneg (by linarith : 0 ≤ A) en])
      have reg (z : Plane) (hz : ‖z‖ ≤ d) : ContDiffAt ℝ ω V z :=
        vector_analytic hn hJ (fun i => (box.contained _ (domain hr hL hz) i).trans (hΩ i).2)
      refine ⟨?_,fun w => ?_⟩
      · change q ∈ ball 0 (d/2)
        rw [mem_ball,dist_zero_right]
        exact start.trans_lt (by linarith)
      · obtain ⟨ra,ri,weights,order⟩ := oriented_bounds T w (F.order θ.1 θ.2) row inv wt
        exact cell_of_stage_path T w V (φ J) ap ad d1 b1 k1 p1 hr.1 hh stay acc ra ri weights order
          bound lip reg gLip xa start speed fast

end
end RKPilot.SmallStep.CompactFold
