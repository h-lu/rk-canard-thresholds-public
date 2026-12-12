module
public import RKPilot.GeneralTableau.ActualInnerTube
public import RKPilot.GeneralTableau.StripHessian
import all RKPilot.GeneralTableau.StripHessian

/-! First variations for the inward projection. The input coordinates are outward
physical distance and divided height. The target height uses the target abscissa. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.InnerProjection
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ}

private abbrev State := Plane × ℝ
private def along (w : Wing) : State := ((outward w,0),0)
private def up : State := (0,1)

private theorem unit_along (w : Wing) : ‖along w‖ = 1 := by
  cases w <;> norm_num [along,outward,Prod.norm_def]

private theorem unit_up : ‖up‖ = 1 := by norm_num [up,Prod.norm_def]

/-- Compare the directional derivative with the forward chord on the same
line. Only the second variation in that direction enters the error. -/
private theorem chord {f : State → ℝ} {s a : State} {t k : ℝ} (tp : 0 < t)
    (reg : ∀ l ∈ Icc 0 t, ContDiffAt ℝ 2 f (s+l • a))
    (second : ∀ l ∈ Icc 0 t, |secondVariation f (s+l • a) a a| ≤ k) :
    |fderiv ℝ f s a-(f (s+t • a)-f s)/t| ≤ k*t := by
  let line := fun l : ℝ => s+l • a
  let g := fun l => f (line l)
  let dg := fun l => fderiv ℝ f (line l) a
  have dl (l : ℝ) : HasDerivAt line a l := by simpa [line] using ((hasDerivAt_id l).smul_const a).const_add s
  have gd (l) (hl : l ∈ Icc 0 t) : HasDerivAt g (dg l) l :=
    ((reg l hl).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (dl l)
  have dd (l) (hl : l ∈ Icc 0 t) : HasDerivAt dg (secondVariation f (line l) a a) l := by
    have h : DifferentiableAt ℝ (fderiv ℝ f) (line l) := ((reg l hl).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [SecondVariation.apply_eq]
    exact
      ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp_hasDerivAt l
        (h.hasFDerivAt.comp_hasDerivAt l (dl l)))
  obtain ⟨y,hy,val⟩ := exists_deriv_eq_slope g tp
    (fun l hl => (gd l hl).continuousAt.continuousWithinAt)
    (fun l hl => (gd l ⟨hl.1.le,hl.2.le⟩).differentiableAt.differentiableWithinAt)
  have yi : y ∈ Icc 0 t := ⟨hy.1.le,hy.2.le⟩
  have z : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,tp.le⟩
  have mv := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := dg)
    (fun l hl => (dd l hl).differentiableAt)
    (fun l hl => ((dd l hl).deriv ▸ second l hl : |deriv dg l| ≤ k)) yi z
  have kp := (abs_nonneg _).trans (second 0 z)
  rw [(gd y yi).deriv] at val
  simpa [dg,g,line,abs_of_pos hy.1] using
    (mv.trans (mul_le_mul_of_nonneg_left (show ‖(0:ℝ)-y‖ ≤ t by simp [abs_of_pos hy.1,hy.2.le]) kp) |>
      fun b => (show |dg 0-(g t-g 0)/(t-0)| ≤ k*t from val ▸ b))

/-- The signed leading normal rate, valid for every divided input height. -/
theorem normal_rate {J : Data ρ} {φ : ℝ → ℝ} {δ M u : ℝ} (ref : InnerReference.Bounds J φ δ M)
    (w : Wing) (L : ℝ) (hu : u ∈ Ioc 0 δ) :
    ∃ k ∈ Icc (1/2:ℝ) 6, ∀ v, w.sign*imbalance J φ (base w L u) v =
      -(k*u)*(v-collarGamma J φ (base w L u)) := by
  let x := outward w*u
  let m := deriv φ x
  let c := InnerReference.transverse J φ x
  have ax : |x| = u := by cases w <;> simp [x,outward,abs_of_pos hu.1]
  have nz : x ≠ 0 := by intro e; rw [e,abs_zero] at ax; exact hu.1.ne ax
  have hx := ax.trans_le hu.2
  obtain ⟨ml,mh⟩ := ref.slope x hx nz
  obtain ⟨cl,ch⟩ := ref.vertical x hx
  change 1 ≤ m/x at ml
  change m/x ≤ 3 at mh
  change -2 ≤ c at cl
  change c ≤ -(1/2) at ch
  have mn : m ≠ 0 := by intro e; rw [e,zero_div] at ml; norm_num at ml
  let k := m/x*(-c)
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · exact (show (1/2:ℝ) = 1*(1/2) by ring).trans_le
      (mul_le_mul ml (by linarith) (by norm_num) (by linarith))
  · exact (mul_le_mul mh (show -c ≤ 2 by linarith) (by linarith) (by norm_num)).trans_eq (by norm_num)
  · intro v
    let W := v-collarGamma J φ (x,L)
    have speed := ref.fast x L W hx nz
    rw [show collarGamma J φ (x,L)+W = v by dsimp [W]; ring] at speed
    have eq : (parts J 0 0 (x,φ x)).2 = m*collarReducedSpeed J φ x := by
      change _ = m*(_/m); field_simp
    change w.sign*((parts J 0 0 (x,φ x)).2-m*criticalFast J φ (x,L) v) = -(k*u)*W
    rw [eq,speed]
    change w.sign*(m*collarReducedSpeed J φ x-m*(collarReducedSpeed J φ x+c*W)) = _
    have coef : w.sign*(m*c) = k*u := by
      cases w <;> simp [k,x,outward,Wing.sign,hu.1.ne',div_mul_eq_mul_div]
      field_simp [hu.1.ne']
    rw [← coef]
    ring

/-- Raw coordinates of the actual stage output at fixed detuning. -/
def image (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d ν h L : ℝ) (q : Plane) : Plane :=
  let p := chartOutput (oriented T w) J φ d ν (w.sign*h) q.2 (base w L q.1)
  (radius w p, dividedHeight φ ν p)

/-- The first row measures the error from the identity on outward distance.
The other row is the derivative of divided height at the same physical target. -/
structure CellJet (f : Plane → Plane) (q : Plane) (r h C : ℝ) : Prop where
  regular : DifferentiableAt ℝ f q
  projection : ∀ a, |(fderiv ℝ f q a).1-a.1| ≤ C*h*r^2*‖a‖
  forcing : |(fderiv ℝ f q (1,0)).2| ≤ C*h*(q.1+r)
  normal : |(fderiv ℝ f q (0,1)).2| ≤ 1-h*q.1/4+C*h*r^2

private def argument (w : Wing) (L u v : ℝ) : State := (base w L u,v)

private theorem shift_x (w : Wing) (L u v t : ℝ) :
    argument w L u v+t • along w = argument w L (u+t) v := by
  ext <;> simp [argument,along,base]
  ring

private theorem shift_v (w : Wing) (L u v t : ℝ) :
    argument w L u v+t • up = argument w L u (v+t) := by
  ext <;> simp [argument,up]

/-- Extract the two normal columns from the true normal displacement. Sample at
distance r outwards and one unit vertically. Neither chord crosses the fold. -/
private theorem normal_columns {w : Wing} {L u v h r E M K : ℝ} {g : State → ℝ}
    {γ k : ℝ → ℝ} (hp : 0 < h) (rp : 0 < r) (hs : h ≤ 1/6) (up₀ : 0 < u) (u1 : u ≤ 1)
    (Ep : 1 ≤ E) (Mp : 0 ≤ M) (Kp : 0 ≤ K) (small : 18*E*h ≤ 1/4)
    (height : |v-γ u| ≤ K*r) (tube : |v-γ u| ≤ 1)
    (center : |γ (u+r)-γ u| ≤ M*r)
    (coeff : ∀ t ∈ Icc u (u+r), k t ∈ Icc (1/2:ℝ) 6)
    (model : ∀ t ∈ Icc u (u+r), ∀ b ∈ Icc v (v+1),
      |g (argument w L t b)+h*(k t*t)*(b-γ t)| ≤ E*h*(r^2+h*(k t*t)*|b-γ t|))
    (regX : ∀ t ∈ Icc u (u+r), ContDiffAt ℝ 2 g (argument w L t v) ∧
      |secondVariation g (argument w L t v) (along w) (along w)| ≤ E*h)
    (regV : ∀ b ∈ Icc v (v+1), ContDiffAt ℝ 2 g (argument w L u b) ∧
      |secondVariation g (argument w L u b) up up| ≤ E*h*r^2) :
    let s := argument w L u v
    |fderiv ℝ g s (along w)| ≤ (3*E+24*(1+E)*(K+M))*h*(u+r) ∧
      |1+fderiv ℝ g s up| ≤ 1-h*u/4+3*E*h*r^2 := by
  let s := argument w L u v
  have ep : 0 ≤ E := by linarith
  have ur : 0 ≤ u+r := by positivity
  have kp : 0 ≤ K+M := by positivity
  have ul : u ∈ Icc u (u+r) := ⟨le_rfl,by linarith⟩
  have vr : v ∈ Icc v (v+1) := ⟨le_rfl,by linarith⟩
  have kr := coeff u ul
  have kpos (t) (ht : t ∈ Icc u (u+r)) : 0 ≤ k t*t :=
    mul_nonneg (by linarith only [(coeff t ht).1]) (up₀.le.trans ht.1)
  have mass (t) (ht : t ∈ Icc u (u+r)) : k t*t ≤ 6*(u+r) :=
    mul_le_mul (coeff t ht).2 ht.2 (up₀.le.trans ht.1) (by norm_num)
  let A := E+6*(1+E)*(K+M)
  have val (t) (ht : t ∈ Icc u (u+r)) (near : |v-γ t| ≤ (K+M)*r) :
      |g (argument w L t v)| ≤ A*h*r*(u+r) := by
    let m := (k t*t)*(v-γ t)
    have mb : |m| ≤ 6*(u+r)*((K+M)*r) := by
      rw [abs_mul,abs_of_nonneg (kpos t ht)]
      exact mul_le_mul (mass t ht) near (abs_nonneg _) (by positivity)
    have md := model t ht v vr
    have prod : (k t*t)*|v-γ t| = |m| := by simp [m,abs_mul,abs_of_nonneg (kpos t ht)]
    rw [show h*(k t*t)*|v-γ t| = h*|m| by rw [mul_assoc,prod]] at md
    have tri := abs_sub (g (argument w L t v)+h*m) (h*m)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos hp] at tri
    have eq : g (argument w L t v)+h*(k t*t)*(v-γ t) = g (argument w L t v)+h*m := by dsimp [m]; ring
    rw [eq] at md
    have rr : r^2 ≤ r*(u+r) := by nlinarith only [mul_nonneg rp.le up₀.le]
    have hm := mul_le_of_le_one_left (abs_nonneg m) (by linarith only [hs] : h ≤ 1)
    dsimp [A]
    nlinarith only [tri,md,mul_le_mul_of_nonneg_left mb hp.le,
      mul_le_mul_of_nonneg_left (add_le_add rr (hm.trans mb)) (mul_nonneg ep hp.le)]
  have ends := val u ul (height.trans (by nlinarith only [mul_nonneg Mp rp.le]))
  have far := val (u+r) ⟨ul.2,le_rfl⟩ (by
    have tri := abs_sub_le v (γ u) (γ (u+r))
    rw [abs_sub_comm (γ u)] at tri
    linarith only [tri,height,center])
  have hx := chord (f := g) (s := s) (a := along w) rp
    (fun t ht => (shift_x w L u v t).symm ▸ (regX (u+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).1)
    (fun t ht => (shift_x w L u v t).symm ▸ (regX (u+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).2)
  change |fderiv ℝ g s (along w)-(_-_)/r| ≤ _ at hx
  rw [show s+r • along w = _ from shift_x w L u v r] at hx
  have slope : |(g (argument w L (u+r) v)-g s)/r| ≤ 2*A*h*(u+r) := by
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact (abs_sub ..).trans (by linarith only [ends,far])
  have hx' := norm_le_norm_sub_add (fderiv ℝ g s (along w)) ((g (argument w L (u+r) v)-g s)/r)
  have hv := chord (f := g) (s := s) (a := up) zero_lt_one
    (fun t ht => (shift_v w L u v t).symm ▸ (regV (v+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).1)
    (fun t ht => (shift_v w L u v t).symm ▸ (regV (v+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).2)
  rw [show s+(1:ℝ) • up = _ from shift_v w L u v 1,div_one,mul_one] at hv
  have e₀ := model u ul v vr
  have e₁ := model u ul (v+1) ⟨vr.2,le_rfl⟩
  have tw : |v+1-γ u| ≤ 2 := by
    rw [show v+1-γ u = v-γ u+1 by ring]
    exact (abs_add_le ..).trans (by linarith only [tube,abs_one (α := ℝ)])
  have ab (t : ℝ) (bd : |t| ≤ 2) : h*(k u*u)*|t| ≤ 12*h*u :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right kr.2 up₀.le) hp.le) (abs_nonneg t)).trans
      ((mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ h*(6*u))).trans_eq (by ring))
  have mb₀ : h*(k u*u)*|v-γ u| ≤ 6*h*u := by
    have b := mul_le_of_le_one_right (mul_nonneg hp.le (kpos u ul)) tube
    nlinarith only [b,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kr.2 up₀.le) hp.le]
  have difference := abs_sub (g (argument w L u (v+1))+h*(k u*u)*(v+1-γ u))
    (g s+h*(k u*u)*(v-γ u))
  have d : |(g (argument w L u (v+1))-g s)+h*(k u*u)| ≤
      E*h*(2*r^2+18*h*u) := by
    convert difference.trans (add_le_add e₁ e₀) |>.trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ab _ tw)) (by positivity : 0 ≤ E*h))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl mb₀) (by positivity : 0 ≤ E*h))) using 1 <;> ring_nf
  have close : |1+fderiv ℝ g s up| ≤ |1-h*(k u*u)|+
      (E*h*(2*r^2+18*h*u)+E*h*r^2) := by
    calc
      _ = |(1-h*(k u*u))+(((g (argument w L u (v+1))-g s)+h*(k u*u))+
          (fderiv ℝ g s up-(g (argument w L u (v+1))-g s)))| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl ((abs_add_le ..).trans (add_le_add d hv)))
  have safe : h*(k u*u) ≤ 1 := by
    have m := mul_le_mul kr.2 u1 up₀.le (by norm_num : (0:ℝ) ≤ 6)
    nlinarith only [mul_le_mul hs m (kpos u ul) (by norm_num : (0:ℝ) ≤ 1/6)]
  rw [abs_of_nonneg (sub_nonneg.mpr safe)] at close
  refine ⟨?_,?_⟩
  · change |fderiv ℝ g s (along w)| ≤ _
    simp only [Real.norm_eq_abs] at hx'
    dsimp [A] at slope
    nlinarith only [hx',hx,slope,mul_nonneg (mul_nonneg ep hp.le) up₀.le,
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+E) kp) hp.le) ur]
  · nlinarith only [close,mul_le_mul_of_nonneg_right small (mul_nonneg hp.le up₀.le),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kr.1 up₀.le) hp.le]

private def liftDir (w : Wing) : Plane →L[ℝ] State :=
  (((outward w) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod (.snd ℝ ℝ ℝ)

private theorem argument_deriv (w : Wing) (L : ℝ) (q : Plane) :
    HasFDerivAt (fun a : Plane => argument w L a.1 a.2) (liftDir w) q := by
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul (outward w)).prodMk
    (hasFDerivAt_const L q)).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

def projectionConstant (E M K : ℝ) := 4*E+24*(1+E)*(K+M)

def rawOutput (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d ν h : ℝ)
    (s : Plane × ℝ) := chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1

/-- Bounds before any graph transformation. The output and both of its
coordinates are evaluated with the original simultaneous rows. -/
structure RawJets (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h A E : ℝ) : Prop where
  physical : ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 → ∀ dest,
    branch (oriented T w) (vector J (r^2) (r^2*z.2)) U.stageRegion w.sign h (chartInput φ (r^2) v z) dest ↔
      dest = rawOutput T J φ w d (r^2) h (z,v)
  horizontal : let p := rawOutput T J φ w d (r^2) h
    bufferedIncrement U A (fun s => (p s).1-s.1.1) (E*h*r^2)
  displacement : let p := rawOutput T J φ w d (r^2) h
    bufferedIncrement U A (fun s => dividedHeight φ (r^2) (p s)-s.2) (E*h)
  transverse : let p := rawOutput T J φ w d (r^2) h
    ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
      transverseSecondJet (fun s => (p s).1) (fun s => dividedHeight φ (r^2) (p s)) (z,v) (r^2) h E
  step : ∀ z : Plane, |z.1| ≤ U.δ → z.2 ∈ Icc U.Llo U.Lhi → ∀ v, |v| ≤ A+1 →
    StepBounds J φ z v (r^2) h (w.sign*h) E (rawOutput T J φ w d (r^2) h (z,v))

theorem physical_jet {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing} {U : Uniform}
    {d A h r E K M u v L : ℝ} (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M) (Mp : 0 ≤ M) (Kp : 0 ≤ K) (Ep : 1 ≤ E)
    (rp : 0 < r) (hp : 0 < h) (hs : h ≤ 1/6) (small : 18*E*h ≤ 1/4)
    (hL : L ∈ Icc U.Llo U.Lhi) (up₀ : 0 < u) (u1 : u ≤ 1) (room : u+r ≤ U.δ)
    (inside : |v| ≤ A) (height : |v-collarGamma J φ (base w L u)| ≤ K*r)
    (tube : |v-collarGamma J φ (base w L u)| ≤ 1) :
    CellJet (image T J φ w d (r^2) h L) (u,v) r h (projectionConstant E (M*(1+|L|)) K) := by
  let p := rawOutput T J φ w d (r^2) h
  let X := fun s : State => (p s).1-s.1.1
  let N := fun s : State => dividedHeight φ (r^2) (p s)
  let g := fun s : State => N s-s.2
  let s := argument w L u v
  let γ := fun t => collarGamma J φ (base w L t)
  let m := M*(1+|L|)
  let C := projectionConstant E m K
  have ep : 0 ≤ E := by linarith
  have mp : 0 ≤ m := by dsimp [m]; positivity
  have cb : 4*E ≤ C := by dsimp only [C,projectionConstant]; exact le_add_of_nonneg_right (by positivity)
  have sign : |outward w| = 1 := by cases w <;> norm_num [outward]
  have time : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have loc {t : ℝ} (ht : t ∈ Icc u (u+r)) :
      t ∈ Ioc 0 U.δ ∧ |(base w L t).1| = t ∧ base w L t ∈ chartRectangle U := by
    have pos := up₀.trans_le ht.1
    have hi := ht.2.trans room
    have eq : |(base w L t).1| = t := by simp [base,abs_mul,sign,abs_of_pos pos]
    refine ⟨⟨pos,hi⟩,eq,abs_le.mp (eq.trans_le (by linarith only [hi,pos])),?_⟩
    change L ∈ Icc _ _
    exact ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
  have ul : u ∈ Icc u (u+r) := ⟨le_rfl,by linarith⟩
  have rloc := loc (t := u+r) ⟨ul.2,le_rfl⟩
  have localK (t : ℝ) : ∃ k ∈ Icc (1/2:ℝ) 6, t ∈ Ioc 0 U.δ →
      ∀ b, w.sign*imbalance J φ (base w L t) b = -(k*t)*(b-γ t) := by
    by_cases ht : t ∈ Ioc 0 U.δ
    · obtain ⟨k,hk,eq⟩ := normal_rate ref w L ht
      exact ⟨k,hk,fun _ => eq⟩
    · exact ⟨1,by constructor <;> norm_num,fun h => (ht h).elim⟩
  choose k hk rate using localK
  have model (t) (ht : t ∈ Icc u (u+r)) (b) (hb : b ∈ Icc v (v+1)) :
      |g (argument w L t b)+h*(k t*t)*(b-γ t)| ≤ E*h*(r^2+h*(k t*t)*|b-γ t|) := by
    obtain ⟨ht',eq,_⟩ := loc ht
    have bound := (raw.step _ (eq.trans_le ht'.2) hL b
      (abs_le.mpr ⟨by linarith only [hb.1,(abs_le.mp inside).1],by linarith only [hb.2,(abs_le.mp inside).2]⟩)).normal
    have res := rate t ht' b
    have ab := congrArg abs res
    simp only [abs_mul,time,one_mul,abs_neg,abs_of_nonneg (show 0 ≤ k t by linarith only [(hk t).1]),
      abs_of_pos ht'.1] at ab
    change |g (argument w L t b)-w.sign*h*imbalance J φ (base w L t) b| ≤ _ at bound
    rw [show w.sign*h*imbalance J φ (base w L t) b = -(h*(k t*t)*(b-γ t)) by
      calc _ = h*(w.sign*imbalance J φ (base w L t) b) := by ring
           _ = _ := by rw [res]; ring,sub_neg_eq_add,ab] at bound
    simpa only [mul_assoc] using bound
  have center : |γ (u+r)-γ u| ≤ m*r := by
    have src := loc ul
    have nz {t : ℝ} (e : |(base w L t).1| = t) (pos : 0 < t) : (base w L t).1 ≠ 0 :=
      fun h => by rw [h,abs_zero] at e; linarith
    have b := ref.change _ _ L (src.2.1.trans_le src.1.2) (rloc.2.1.trans_le rloc.1.2)
      (nz src.2.1 up₀) (nz rloc.2.1 rloc.1.1)
    have eq : |(base w L (u+r)).1-(base w L u).1| = r := by
      simp [base,mul_add,abs_mul,sign,abs_of_pos rp]
    rw [eq] at b
    exact b
  have vx : ∀ t ∈ Icc u (u+r), ContDiffAt ℝ 2 g (argument w L t v) ∧
      |secondVariation g (argument w L t v) (along w) (along w)| ≤ E*h := by
    intro t ht
    have bv := raw.displacement _ (loc ht).2.2 v (by linarith only [inside])
    exact ⟨bv.1,by simpa only [Real.norm_eq_abs,unit_along,mul_one,g,N,p,argument] using SecondVariation.norm_bound bv.2.2.2 (along w) (along w)⟩
  have vv : ∀ b ∈ Icc v (v+1), ContDiffAt ℝ 2 g (argument w L u b) ∧
      |secondVariation g (argument w L u b) up up| ≤ E*h*r^2 := by
    intro b hb
    have jet := raw.transverse _ (loc ul).2.2 b
      (abs_le.mpr ⟨by linarith only [hb.1,(abs_le.mp inside).1],by linarith only [hb.2,(abs_le.mp inside).2]⟩)
    have nr : ContDiffAt ℝ 2 N (argument w L u b) := jet.normal_regular
    refine ⟨nr.sub contDiffAt_snd,?_⟩
    rw [show secondVariation g (argument w L u b) up up =
        secondVariation N (argument w L u b) up up by
      rw [show g = (fun s : State => N s-s.2) from rfl,
        SecondVariation.sub nr contDiffAt_snd,show secondVariation Prod.snd (argument w L u b) up up = 0 from
          SecondVariation.linear (.snd ℝ Plane ℝ) _ _ _,sub_zero]]
    simpa [up,N,p,argument] using (jet.bounds up up unit_up.le unit_up.le rfl).2
  obtain ⟨horizontal,vertical⟩ := normal_columns hp rp hs up₀ u1 Ep mp Kp small height tube center
    (fun t _ => hk t) model vx vv
  let q : Plane := (u,v)
  let I := fun a : Plane => argument w L a.1 a.2
  have di := argument_deriv w L q
  have xb := raw.horizontal _ (loc ul).2.2 v (by linarith only [inside])
  have dx := (show DifferentiableAt ℝ X s from xb.1.differentiableAt (by decide)).hasFDerivAt
  have dg := ((vx u ul).1.differentiableAt (by decide)).hasFDerivAt
  have dxq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add ((dx.comp q di).const_smul (outward w))
  have dnq := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add (dg.comp q di)
  have eq : image T J φ w d (r^2) h L = fun a : Plane => (a.1+outward w*X (I a),a.2+g (I a)) := by
    funext a
    have oo : outward w*outward w = 1 := by cases w <;> norm_num [outward]
    apply Prod.ext
    · change outward w*(p (I a)).1 = a.1+outward w*((p (I a)).1-outward w*a.1)
      rw [mul_sub,← mul_assoc,oo,one_mul]; ring
    · change N (I a) = a.2+(N (I a)-a.2); ring
  rw [eq]
  have der := dxq.prodMk dnq
  change HasFDerivAt (fun a : Plane => (a.1+outward w*X (I a),a.2+g (I a))) _ (u,v) at der
  refine ⟨der.differentiableAt,?_,?_,?_⟩
  · intro a
    rw [der.fderiv]
    change |(a.1+outward w*(fderiv ℝ X s (liftDir w a)))-a.1| ≤ _
    rw [add_sub_cancel_left,abs_mul,sign,one_mul]
    have op : ‖fderiv ℝ X s‖ ≤ 4*(E*h*r^2) := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro b hb
      exact buffered_gradient raw.horizontal (by positivity) (loc ul).2.2 inside hb.le
    have isom : ‖liftDir w a‖ ≤ ‖a‖ := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨by change |outward w*a.1| ≤ _; simpa [abs_mul,sign] using norm_fst_le a,
        by change ‖(0:ℝ)‖ ≤ _; simp⟩,norm_snd_le a⟩
    exact ((fderiv ℝ X s).le_of_opNorm_le op _).trans (mul_le_mul
      (by nlinarith only [mul_le_mul_of_nonneg_right cb (mul_nonneg hp.le (sq_nonneg r))] :
        4*(E*h*r^2) ≤ C*h*r^2) isom (norm_nonneg _) (mul_nonneg (mul_nonneg (by linarith only [cb,ep] : 0 ≤ C) hp.le) (sq_nonneg r)))
  · rw [der.fderiv]
    change |0+fderiv ℝ g s (liftDir w (1,0))| ≤ C*h*(u+r)
    rw [zero_add,show liftDir w (1,0) = along w by ext <;> simp [liftDir,along]]
    exact horizontal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C,projectionConstant]; linarith : 3*E+24*(1+E)*(K+m) ≤ C) hp.le) (by positivity))
  · rw [der.fderiv]
    change |1+fderiv ℝ g s (liftDir w (0,1))| ≤ 1-h*u/4+C*h*r^2
    rw [show liftDir w (0,1) = up by ext <;> simp [liftDir,up]]
    exact vertical.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [cb,ep] : 3*E ≤ C) hp.le) (sq_nonneg r)))

end
end RKPilot.SmallStep.CompactFold.InnerProjection
