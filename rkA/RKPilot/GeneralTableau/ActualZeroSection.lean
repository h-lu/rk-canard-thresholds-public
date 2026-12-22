module
public import RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Transport the tangent of the whole closed arc, with the original launch
parameter kept fixed across the final cell. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.InnerProjection
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube
open scoped Topology ContDiff
noncomputable section

private def allowance (B G r u : ℝ) := B+G*max (1-u/r) 0

/-- Above u=r damping pays for the position column. Below u=r the mesh
pays for it via the increase of the slope allowance toward the fold. -/
private theorem transport {f : Plane → Plane} {q : Plane} {C r h B G k : ℝ}
    (rp : 0 < r) (hp : 0 < h) (up : 0 < q.1) (Cp : 0 ≤ C) (Bp : 1 ≤ B)
    (cap : 8*C+4 ≤ B) (growth : 16*(2*C+1) ≤ G)
    (small : C*r*(1+B+G)^2 ≤ 1) (mesh : h*r ≤ 1/2)
    (jet : CellJet f q r h C) (drop : h*r^2/8 ≤ q.1-(f q).1)
    (slope : |k| ≤ allowance B G r q.1) :
    let d := fderiv ℝ f q (1,k)
    |d.1-1| ≤ C*(1+B+G)*h*r^2 ∧ d.1 ∈ Icc (1/2:ℝ) (3/2) ∧
      |d.2/d.1| ≤ allowance B G r (f q).1 := by
  let u := q.1
  let t := (f q).1
  let S := allowance B G r u
  let S' := allowance B G r t
  let P := B+G
  let J := fderiv ℝ f q
  let d := J (1,k)
  have Gp : 0 ≤ G := by linarith
  have oneP : 1 ≤ P := by dsimp [P]; linarith
  have base : B ≤ S := le_add_of_nonneg_right (mul_nonneg Gp (le_max_right ..))
  have S1 : 1 ≤ S := Bp.trans base
  have Sp : 0 ≤ S := by linarith
  have Stop : S ≤ P := by
    have b : max (1-u/r) 0 ≤ 1 := max_le (by linarith only [div_nonneg up.le rp.le]) zero_le_one
    exact add_le_add le_rfl (mul_le_of_le_one_right Gp b)
  have inc : t ≤ u := by linarith only [drop,mul_pos hp (sq_pos_of_pos rp)]
  have monotone : S ≤ S' := by
    have b : 1-u/r ≤ 1-t/r := sub_le_sub_left (div_le_div_of_nonneg_right inc rp.le) 1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max b le_rfl) Gp)
  have unit : ‖((1,k) : Plane)‖ ≤ 1+P := norm_prod_le_iff.mpr
    ⟨by change |(1:ℝ)| ≤ _; rw [abs_one]; linarith,by change |k| ≤ _; linarith only [slope,Stop]⟩
  have err : |d.1-1| ≤ C*h*r^2*(1+P) := (jet.projection (1,k)).trans
    (mul_le_mul_of_nonneg_left unit (by positivity))
  have pp : 0 ≤ 1+P := by linarith
  have budget : C*r*(1+P)^2 ≤ 1 := by simpa only [P,add_assoc] using small
  have hr : C*h*r^2*(1+P) ≤ h*r := by
    have a : 1+P ≤ (1+P)^2 := by nlinarith only [oneP,sq_nonneg P]
    nlinarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left a (mul_nonneg Cp rp.le)).trans budget)
      (mul_nonneg hp.le rp.le)]
  obtain ⟨lo,hi⟩ := abs_le.mp (err.trans (hr.trans mesh))
  have dp : 0 < d.1 := by linarith
  have bnd : 0 ≤ 1-h*u/4+C*h*r^2 := (abs_nonneg _).trans jet.normal
  have v : |d.2| ≤ C*h*(u+r)+(1-h*u/4+C*h*r^2)*S := by
    have iden : ((1,k) : Plane) = (1,0)+k • ((0,1):Plane) := by ext <;> simp
    change |(J (1,k)).2| ≤ _
    rw [iden,map_add,map_smul,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    apply (abs_add_le ..).trans (add_le_add jet.forcing ?_)
    rw [abs_mul,mul_comm]
    exact mul_le_mul jet.normal slope (abs_nonneg _) bnd
  have Serr : S*(1-d.1) ≤ S*(C*h*r^2*(1+P)) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp err).1]) Sp
  have pay : C*h*r^2*S+S*(C*h*r^2*(1+P)) ≤ h*r := by
    have coef : S+S*(1+P) ≤ (1+P)^2 := by
      nlinarith only [Stop,mul_le_mul_of_nonneg_right Stop pp]
    nlinarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left coef (mul_nonneg Cp rp.le)).trans budget)
      (mul_nonneg hp.le rp.le)]
  have deficit : |d.2|-S*d.1 ≤ h*(C*(u+r)-B*u/4+r) := by
    nlinarith only [v,Serr,pay,mul_le_mul_of_nonneg_right base (mul_nonneg hp.le up.le)]
  refine ⟨err.trans_eq (by dsimp [P]; ring),⟨by linarith only [lo],by linarith only [hi]⟩,?_⟩
  change |d.2/d.1| ≤ S'
  rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
  by_cases outer : r ≤ u
  · apply le_trans _ (mul_le_mul_of_nonneg_right monotone dp.le)
    have dr : C*(u+r)-B*u/4+r ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_left outer Cp,outer,mul_le_mul_of_nonneg_right cap up.le]
    linarith only [deficit,mul_nonpos_of_nonneg_of_nonpos hp.le dr]
  · have ur : u ≤ r := le_of_not_ge outer
    have step : (S'-S)*d.1 ≥ (2*C+1)*h*r := by
      have dif : S'-S = G*((u-t)/r) := by
        dsimp only [S,S',allowance]
        rw [max_eq_left (sub_nonneg.mpr ((div_le_one rp).mpr (inc.trans ur))),
          max_eq_left (sub_nonneg.mpr ((div_le_one rp).mpr ur))]
        ring
      rw [dif]
      have dt : h*r/8 ≤ (u-t)/r := (le_div_iff₀ rp).mpr ((by ring : h*r/8*r = h*r^2/8) ▸ drop)
      have a := mul_le_mul_of_nonneg_left dt Gp
      have b := mul_le_mul_of_nonneg_right growth (by positivity : 0 ≤ h*r/8)
      nlinarith only [mul_le_mul (b.trans a) (show 1/2 ≤ d.1 by linarith only [lo]) (by norm_num)
        (mul_nonneg Gp (div_nonneg (sub_nonneg.mpr inc) rp.le))]
    have f : C*(u+r)-B*u/4+r ≤ (2*C+1)*r := by
      nlinarith only [mul_le_mul_of_nonneg_left ur Cp,mul_nonneg (zero_le_one.trans Bp) up.le]
    nlinarith only [deficit,step,mul_le_mul_of_nonneg_left f hp.le]

/-- The actual planar change of coordinates is invertible for positive radius,
including at and across the section. -/
def coordinates (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (p : Plane) : Plane :=
  (radius w p,dividedHeight φ (r^2) p)

theorem reconstruct (φ : ℝ → ℝ) (w : Wing) {r : ℝ} (rp : 0 < r) (L : ℝ) (p : Plane) :
    chartInput φ (r^2) (coordinates φ w r p).2 (base w L (coordinates φ w r p).1) = p := by
  have sq : outward w*outward w = 1 := by cases w <;> norm_num [outward]
  have x : (base w L (radius w p)).1 = p.1 := by dsimp [base,OverlapOrbit.radius]; rw [← mul_assoc,sq,one_mul]
  refine Prod.ext ?_ ?_
  · exact x
  change φ (base w L (radius w p)).1+r^2*((p.2-φ p.1)/r^2) = p.2
  rw [x]; field_simp [rp.ne']; ring

theorem image_coordinates {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (w : Wing) (d r h L : ℝ) (rp : 0 < r) (p : Plane) :
    image T J φ w d (r^2) h L (coordinates φ w r p) =
      coordinates φ w r (advance T J d (r^2) h L w p) := by
  unfold image chartOutput chartStages
  rw [reconstruct φ w rp L p]
  rfl

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- The whole arc at a fixed iterate, parametrized by its original launch distance. -/
def arcPoint (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d r h L : ℝ)
    (S : Plane → ℝ) (i : ℕ) (u : ℝ) :=
  orbit T J d r h L w (collarGraphPoint φ (r^2) S (base w L u)) i

def arcCoordinates (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d r h L : ℝ)
    (S : Plane → ℝ) (i : ℕ) (u : ℝ) := coordinates φ w r (arcPoint T J φ w d r h L S i u)

private theorem launch_coordinates (rp : 0 < r) :
    arcCoordinates T J φ w d r h L S 0 = fun u => (u,S (base w L u)) := by
  funext u
  refine Prod.ext (radius_base w L u) ?_
  change (φ (base w L u).1+r^2*S (base w L u)-φ (base w L u).1)/r^2 = _
  field_simp [rp.ne']; ring

private theorem next_coordinates (rp : 0 < r) (i : ℕ) :
    arcCoordinates T J φ w d r h L S (i+1) =
      image T J φ w d (r^2) h L ∘ arcCoordinates T J φ w d r h L S i := by
  funext u
  rw [Function.comp_apply]
  unfold arcCoordinates
  rw [image_coordinates _ _ _ _ _ _ _ _ rp]
  unfold arcPoint orbit
  rw [Function.iterate_succ_apply']

private def tangent (p : ℝ → Plane) (t bound : ℝ) : Prop :=
  ∃ l > (0:ℝ), ∃ k, |k| ≤ bound ∧ HasDerivAt p (l • ((1,k):Plane)) t

private theorem tangent_deriv {p : ℝ → Plane} {t B : ℝ} (b : tangent p t B) :
    0 < deriv (fun u => (p u).1) t ∧ ContinuousAt (fun u => (p u).1) t := by
  obtain ⟨l,lp,k,_,der⟩ := b
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t der
  change HasDerivAt (fun u => (p u).1) (l*1) t at x
  exact ⟨x.deriv ▸ (by simpa using lp),x.continuousAt⟩

private theorem launch_tangent {ℓ B G : ℝ} (rp : 0 < r) (Gp : 0 ≤ G) (seed : ℓ ≤ B)
    (collar : CollarChoice T J φ U w d r h ℓ S e) (u : ℝ) :
    tangent (arcCoordinates T J φ w d r h L S 0) u (allowance B G r u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := collar
  have dx := ((hasDerivAt_id u).const_mul (outward w)).prodMk (hasDerivAt_const u L)
  let dir : Plane := (outward w,0)
  have bd : HasDerivAt (base w L) dir u := by
    change HasDerivAt (fun t : ℝ => (outward w*t,L)) (outward w,0) u
    simpa using dx
  have dn := (c.smooth.differentiable (by decide) (base w L u)).hasFDerivAt.comp_hasDerivAt u bd
  have mag : ‖dir‖ = 1 := by cases w <;> norm_num [dir,outward,Prod.norm_def]
  have b := (fderiv ℝ S (base w L u)).le_of_opNorm_le (c.first _) dir
  rw [mag,mul_one] at b
  rw [launch_coordinates rp]
  refine ⟨1,zero_lt_one,_,b.trans (seed.trans (le_add_of_nonneg_right (mul_nonneg Gp (le_max_right ..)))),?_⟩
  simpa using (hasDerivAt_id u).prodMk dn

private theorem phase_tangents {ℓ B G C K u : ℝ} {N : ℕ} (rp : 0 < r) (hp : 0 < h)
    (Cp : 0 ≤ C) (Bp : 1 ≤ B) (cap : 8*C+4 ≤ B) (growth : 16*(2*C+1) ≤ G)
    (small : C*r*(1+B+G)^2 ≤ 1) (mesh : h*r ≤ 1/2) (kr : K*r ≤ 1/128)
    (seed : ℓ ≤ B) (start : u < U.δ) (c : CollarChoice T J φ U w d r h ℓ S e)
    (cells : JetTube T J φ U w d r h L K C)
    (kept : Retained T J φ U w d r h L K (collarGraphPoint φ (r^2) S (base w L u)) N) :
    let g := arcCoordinates T J φ w d r h L S
    let x := fun i t => (g i t).1
    (∀ i ≤ N+1, tangent (g i) u (allowance B G r (x i u))) ∧
    ∀ i ≤ N, let D := deriv (x (i+1)) u/deriv (x i) u
      |D-1| ≤ C*(1+B+G)*h*r^2 ∧ D ∈ Icc (1/2:ℝ) (3/2) := by
  let g := arcCoordinates T J φ w d r h L S
  let x := fun i t => (g i t).1
  let f := image T J φ w d (r^2) h L
  have rec' (i) : g (i+1) = f ∘ g i := next_coordinates rp i
  have pos (i) (hi : i ≤ N) : 0 < x i u := (div_pos_iff_of_pos_right rp).mp (kept.positive i hi)
  have drift (i) (hi : i ≤ N) : h*r^2/8 ≤ x i u-x (i+1) u := by
    have b := (kept.edge i hi).2.1
    change h*r/8 ≤ x i u/r-x (i+1) u/r at b
    rw [← sub_div] at b
    nlinarith only [(le_div_iff₀ rp).mp b]
  have upper (i) (hi : i ≤ N+1) : x i u < U.δ := by
    induction i with
    | zero => simpa [x,g,launch_coordinates rp] using start
    | succ i ih => linarith only [ih (by omega),drift i (by omega),mul_pos hp (sq_pos_of_pos rp)]
  have cell (i) (hi : i ≤ N) : CellJet f (g i u) r h C := by
    apply cells _ ⟨pos i hi,upper i (by omega)⟩
    let p := arcPoint T J φ w d r h L S i u
    have xpos : (base w L (radius w p)).1 = p.1 := by
      cases w <;> simp [base,OverlapOrbit.radius,outward]
    have hgt := (kept.height i hi).trans (min_le_right ..)
    change |dividedHeight φ (r^2) p-collarGamma J φ (p.1,L)| ≤ K*r at hgt
    change |dividedHeight φ (r^2) p-collarGamma J φ (base w L (radius w p))| ≤ _
    rw [show base w L (radius w p) = (p.1,L) from Prod.ext xpos rfl]
    exact le_min (hgt.trans kr) hgt
  have step (i) (hi : i ≤ N) (prev : tangent (g i) u (allowance B G r (x i u))) :
      tangent (g (i+1)) u (allowance B G r (x (i+1) u)) ∧
      let D := deriv (x (i+1)) u/deriv (x i) u
      |D-1| ≤ C*(1+B+G)*h*r^2 ∧ D ∈ Icc (1/2:ℝ) (3/2) := by
    obtain ⟨l,lp,k,b,der⟩ := prev
    let j := fderiv ℝ f (g i u) ((1,k):Plane)
    have atNext : f (g i u) = g (i+1) u := by rw [rec']; rfl
    obtain ⟨err,range,tilt⟩ := transport rp hp (pos i hi) Cp Bp cap growth small mesh (cell i hi)
      (atNext ▸ drift i hi) b
    have jp : 0 < j.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) range.1
    have next := (cell i hi).regular.hasFDerivAt.comp_hasDerivAt u der
    rw [map_smul,← rec'] at next
    have row : HasDerivAt (g (i+1)) (l • j) u := next
    have D0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u der
    have D1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u row
    change HasDerivAt (x i) (l*1) u at D0
    change HasDerivAt (x (i+1)) (l*j.1) u at D1
    refine ⟨⟨l*j.1,mul_pos lp jp,j.2/j.1,by change _ ≤ allowance B G r (g (i+1) u).1; rw [← atNext]; exact tilt,?_⟩,?_⟩
    · convert row using 1
      ext <;> simp
      field_simp
    · dsimp only
      rw [D1.deriv,D0.deriv,mul_one,mul_div_cancel_left₀ _ lp.ne']
      exact ⟨err,range⟩
  have tang (i) (hi : i ≤ N+1) : tangent (g i) u (allowance B G r (x i u)) := by
    induction i with
    | zero =>
      have init : x 0 u = u := by simp [x,g,launch_coordinates rp]
      rw [init]
      exact launch_tangent rp (by linarith only [growth,Cp]) seed c u
    | succ i ih => exact (step i (by omega) (ih (by omega))).1
  exact ⟨tang,fun i hi => (step i hi (tang i (by omega))).2⟩

private theorem secant {p : ℝ → Plane} {lo hi a b C : ℝ}
    (jets : ∀ t ∈ Icc lo hi, tangent p t C) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    |(p b).2-(p a).2| ≤ C*|(p b).1-(p a).1| := by
  let x := fun t => (p t).1
  let v := fun t => (p t).2
  have ordered {a b : ℝ} (aa : a ∈ Icc lo hi) (bb : b ∈ Icc lo hi) (ab : a < b) :
      |v b-v a| ≤ C*|x b-x a| := by
    have cols (t) (ht : t ∈ Icc a b) := jets t (Icc_subset_Icc aa.1 bb.2 ht)
    have df (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ p t := by
      obtain ⟨_,_,_,_,jet⟩ := cols t ht
      exact jet.differentiableAt
    obtain ⟨t,ht,eq⟩ := exists_ratio_deriv_eq_ratio_slope x ab
      (fun t b => (df t b).fst.continuousAt.continuousWithinAt)
      (fun t b => (df t ⟨b.1.le,b.2.le⟩).fst.differentiableWithinAt) v
      (fun t b => (df t b).snd.continuousAt.continuousWithinAt)
      (fun t b => (df t ⟨b.1.le,b.2.le⟩).snd.differentiableWithinAt)
    obtain ⟨l,lp,k,km,jet⟩ := cols t ⟨ht.1.le,ht.2.le⟩
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t jet
    have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t jet
    change HasDerivAt x (l*1) t at dx
    change HasDerivAt v (l*k) t at dy
    rw [dx.deriv,dy.deriv,mul_one] at eq
    have val : v b-v a = k*(x b-x a) := by
      apply mul_right_cancel₀ lp.ne'
      exact eq.trans (by ring)
    rw [val,abs_mul]; exact mul_le_mul_of_nonneg_right km (abs_nonneg _)
  rcases lt_trichotomy a b with ab|eq|ba
  · exact ordered ha hb ab
  · simp [eq]
  · simpa only [abs_sub_comm (v a) (v b),abs_sub_comm (x a) (x b)] using ordered hb ha ba

/-- The images are indexed through the first crossing of the inner endpoint.
Their two endpoint orbits meet at each seam. The section value ranges over
all these physical images at the one fixed detuning. -/
structure SectionArc (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L C : ℝ) (S : Plane → ℝ) (a : ℝ) (N : ℕ) : Prop where
  positive : ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) a, 0 < (arcCoordinates T J φ w d r h L S i t).1
  edge : ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) a, ∀ dest,
    branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h
      (arcPoint T J φ w d r h L S i t) dest ↔ dest = arcPoint T J φ w d r h L S (i+1) t
  seam : ∀ i ≤ N, arcPoint T J φ w d r h L S (i+1) a = arcPoint T J φ w d r h L S i (3*U.δ/4)
  ordered : ∀ i ≤ N+1, StrictMonoOn (fun t => innerRadius w r (arcPoint T J φ w d r h L S i t))
    (Icc (3*U.δ/4) a)
  distortion : ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) a,
    let x := fun j s => (arcCoordinates T J φ w d r h L S j s).1
    let D := deriv (x (i+1)) t/deriv (x i) t
    0 < deriv (x i) t ∧ |D-1| ≤ C*(h*r)*r ∧ D ∈ Icc (1/2:ℝ) (3/2)
  divided : ∀ i ≤ N+1, ∀ s ∈ Icc (3*U.δ/4) a, ∀ t ∈ Icc (3*U.δ/4) a,
    let p := arcPoint T J φ w d r h L S i
    |dividedHeight φ (r^2) (p t)-dividedHeight φ (r^2) (p s)| ≤
      C*r*|innerRadius w r (p t)-innerRadius w r (p s)|
  centered : ∀ i ≤ N+1, ∀ s ∈ Icc (3*U.δ/4) a, ∀ t ∈ Icc (3*U.δ/4) a,
    let p := arcPoint T J φ w d r h L S i
    0 < radius w (p s) → 0 < radius w (p t) →
      |excess J φ (r^2) L (p t)-excess J φ (r^2) L (p s)| ≤
        C*r*|innerRadius w r (p t)-innerRadius w r (p s)|
  cover : let z := fun t => innerRadius w r (arcPoint T J φ w d r h L S (N+1) t)
    z '' Icc (3*U.δ/4) a = Icc (z (3*U.δ/4)) (z a) ∧ z (3*U.δ/4) ≤ 0 ∧ 0 < z a
  phase : ∃! t, t ∈ Icc (3*U.δ/4) a ∧ (arcPoint T J φ w d r h L S (N+1) t).1 = 0
  sectionValue : ∃! y : ℝ, ∃ i ≤ N+1, ∃ t ∈ Icc (3*U.δ/4) a, arcPoint T J φ w d r h L S i t = (0,y)

private theorem section_of_interval {ℓ σ K C B G : ℝ}
    (rp : 0 < r) (hp : 0 < h) (δp : 0 < U.δ) (sp : 0 < σ) (Cp : 0 ≤ C)
    (Bp : 1 ≤ B) (cap : 8*C+4 ≤ B) (growth : 16*(2*C+1) ≤ G) (seed : ℓ ≤ B)
    (small : C*r*(1+B+G)^2 ≤ 1) (mesh : h*r ≤ 1/2) (kr : K*r ≤ 1/128)
    (room : 3*(h*r^2) ≤ U.δ/8)
    (c : CollarChoice T J φ U w d r h ℓ S e) (overlap : PhysicalOverlap T J φ U w (r^2) h σ L S e)
    (arc : ArcRetention T J φ U w d r h L K S e) (center : CenterChange J φ U w L C)
    (cells : JetTube T J φ U w d r h L K C) :
    ∃ a ∈ Icc (3*U.δ/4+h*r^2/64) (3*U.δ/4+3*(h*r^2)), inward w e L a = 3*U.δ/4 ∧
      ∃ N > 0, SectionArc T J φ U w d r h L (C*(1+B+G)+B+3*G+C) S a N := by
  obtain ⟨a,range,ea,ret⟩ := arc
  let lo := 3*U.δ/4
  let I := Icc lo a
  let p := arcPoint T J φ w d r h L S
  let g := arcCoordinates T J φ w d r h L S
  let x := fun i t => (g i t).1
  let z := fun i t => x i t/r
  have la : lo ≤ a := by dsimp [lo]; linarith only [range.1,mul_pos hp (sq_pos_of_pos rp)]
  have left : lo ∈ I := left_mem_Icc.mpr la
  have right : a ∈ I := right_mem_Icc.mpr la
  have high {t : ℝ} (ht : t ∈ I) : t < U.δ := by linarith only [ht.2,range.2,room,δp]
  have Gp : 0 ≤ G := by linarith
  choose stop nz cert last using ret
  let N := stop lo left
  have inner : ∀ i ≤ N, 0 < x i lo := fun i hi =>
    (div_pos_iff_of_pos_right rp).mp ((cert lo left).positive i hi)
  have per (t) (ht : t ∈ I) := phase_tangents rp hp Cp Bp cap growth small mesh kr seed (high ht)
    c cells (cert t ht)
  have mono (i : ℕ) (all : ∀ t, ∀ ht : t ∈ I, i ≤ stop t ht+1) : StrictMonoOn (x i) I := by
    have d (t) (ht : t ∈ I) := tangent_deriv ((per t ht).1 i (all t ht))
    exact strictMonoOn_of_deriv_pos (convex_Icc ..) (fun t ht => (d t ht).2.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).1)
  -- A shorter individual lifetime would put a nonpositive vertex on a
  -- strictly increasing image whose inner endpoint is still positive.
  have common (i) (hi : i ≤ N+1) : ∀ t, ∀ ht : t ∈ I, i ≤ stop t ht+1 := by
    induction i with
    | zero => intros; omega
    | succ i ih =>
      have all := ih (by omega)
      have order := mono i all
      intro t ht
      have pos := (inner i (by omega)).trans_le (order.monotoneOn left ht ht.1)
      have pre := all t ht
      by_contra! fail
      have eq : i = stop t ht+1 := by omega
      rw [eq] at pos
      have cross := (cert t ht).crossing.2
      exact (not_lt_of_ge cross) (div_pos pos rp)
  have live (i) (hi : i ≤ N) (t) (ht : t ∈ I) : i ≤ stop t ht := by
    have b := common (i+1) (by omega) t ht
    omega
  have ord (i) (hi : i ≤ N+1) := mono i (common i hi)
  have pos (i) (hi : i ≤ N) (t) (ht : t ∈ I) : 0 < x i t :=
    (inner i hi).trans_le ((ord i (by omega)).monotoneOn left ht ht.1)
  have scale (i t) : z i t = innerRadius w r (p i t) := rfl
  have oz (i) (hi : i ≤ N+1) : StrictMonoOn (z i) I :=
    fun t ht s hs ts => div_lt_div_of_pos_right (ord i hi ht hs ts) rp
  have seam (i) : p (i+1) a = p i lo := by
    let start := fun u => collarGraphPoint φ (r^2) S (base w L u)
    have band : a ∈ Icc (U.δ/2-σ) U.δ := ⟨by dsimp [lo] at la; linarith,(high right).le⟩
    obtain ⟨_,point,law⟩ := overlap.exact_step a band
    have first := ((cert a right).edge 0 (Nat.zero_le _)).1
    have old : advance T J d (r^2) h L w (start a) = start lo := by
      have br := (first _).mpr rfl
      have eq := (law.2.1 _).mp br
      rw [point,ea] at eq
      exact eq
    change (advance T J d (r^2) h L w)^[i+1] (start a) = (advance T J d (r^2) h L w)^[i] (start lo)
    rw [Function.iterate_succ_apply,old]
  have low := (cert lo left).crossing.2
  have low' : z (N+1) lo ≤ 0 := low
  have far : 0 < z (N+1) a := by rw [scale,seam]; exact div_pos (inner N le_rfl) rp
  have tan (i) (hi : i ≤ N+1) (t) (ht : t ∈ I) : tangent (g i) t (B+3*G) := by
    obtain ⟨l,lp,k,kb,der⟩ := (per t ht).1 i (common i hi t ht)
    have floor : -(3/2:ℝ) ≤ x i t/r := by
      by_cases before : i ≤ stop t ht
      · have positiveHere : 0 < x i t/r := (cert t ht).positive i before
        linarith only [positiveHere]
      · have lim := common i hi t ht
        have eq : i = stop t ht+1 := by omega
        rw [eq]
        have b := (cert t ht).crossing.1
        change -(3*(h*r)) < x (stop t ht+1) t/r at b
        linarith only [b,mesh]
    have b : max (1-x i t/r) 0 ≤ 3 := max_le (by linarith only [floor]) (by norm_num)
    exact ⟨l,lp,k,kb.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left b Gp).trans_eq (mul_comm G 3))),der⟩
  have cont (i) (hi : i ≤ N+1) : ContinuousOn (z i) I :=
    fun t ht => ((tangent_deriv (tan i hi t ht)).2.div_const r).continuousWithinAt
  have cover := ContinuousOn.image_Icc_of_monotoneOn la (cont (N+1) le_rfl) (oz _ le_rfl).monotoneOn
  have zero : (0:ℝ) ∈ z (N+1) '' I := cover ▸ ⟨low',far.le⟩
  obtain ⟨t₀,ht₀,hit⟩ := zero
  have zero_iff (i t) : (p i t).1 = 0 ↔ z i t = 0 := by
    have dir : outward w ≠ 0 := by cases w <;> norm_num [outward]
    change _ ↔ outward w*(p i t).1/r = 0
    simp [dir,rp.ne']
  have phase : ∃! t, t ∈ I ∧ (p (N+1) t).1 = 0 :=
    ⟨t₀,⟨ht₀,(zero_iff ..).mpr hit⟩,fun t ht =>
      (oz (N+1) le_rfl).injOn ht.1 ht₀ (((zero_iff ..).mp ht.2).trans hit.symm)⟩
  let Z := C*(1+B+G)+B+3*G+C
  have costp : 0 ≤ C*(1+B+G) := mul_nonneg Cp (by linarith)
  have cost : C*(1+B+G) ≤ Z := by dsimp [Z]; linarith
  have extra : B+3*G+C ≤ Z := by dsimp [Z]; linarith
  have delta (i s t) : r*|z i t-z i s| = |x i t-x i s| := by
    dsimp only [z]; rw [← sub_div,abs_div,abs_of_pos rp,mul_div_cancel₀ _ rp.ne']
  have ub (i) (hi : i ≤ N+1) (t) (ht : t ∈ I) : x i t < U.δ := by
    induction i with
    | zero => simpa [x,g,launch_coordinates rp] using high ht
    | succ i ih =>
      have pre := (cert t ht).edge i (live i (by omega) t ht)
      have drift := pre.2.1
      change h*r/8 ≤ x i t/r-x (i+1) t/r at drift
      have lt : x (i+1) t/r < x i t/r := by linarith only [drift,mul_pos hp rp]
      exact ((div_lt_div_iff_of_pos_right rp).mp lt).trans (ih (by omega))
  refine ⟨a,range,ea,N,nz lo left,⟨pos,fun i hi t ht => ((cert t ht).edge i (live i hi t ht)).1,
    fun i _ => seam i,oz,?_,?_,?_,⟨cover,low',far⟩,phase,?_⟩⟩
  · intro i hi t ht
    obtain ⟨err,rng⟩ := (per t ht).2 i (live i hi t ht)
    exact ⟨(tangent_deriv (tan i (by omega) t ht)).1,err.trans (by nlinarith only [mul_le_mul_of_nonneg_right cost (mul_nonneg hp.le (sq_nonneg r))]),rng⟩
  · intro i hi s hs t ht
    have chord := secant (fun q hq => tan i hi q hq) hs ht
    change |(g i t).2-(g i s).2| ≤ Z*r*|z i t-z i s|
    rw [mul_assoc,delta]
    exact chord.trans (mul_le_mul_of_nonneg_right (by linarith only [extra,Cp]) (abs_nonneg _))
  · intro i hi s hs t ht
    dsimp only
    intro ps pt
    have chord := secant (fun q hq => tan i hi q hq) hs ht
    have γ := center (x i s) ⟨ps,(ub i hi s hs).le⟩ (x i t) ⟨pt,(ub i hi t ht).le⟩
    have xb (b) : base w L (x i b) = ((p i b).1,L) := by
      refine Prod.ext ?_ rfl
      change outward w*(outward w*(p i b).1) = _
      cases w <;> simp [outward]
    rw [xb,xb] at γ
    change |((g i t).2-collarGamma J φ ((p i t).1,L))-((g i s).2-collarGamma J φ ((p i s).1,L))| ≤ Z*r*|z i t-z i s|
    rw [mul_assoc,delta,sub_sub_sub_comm]
    change |(g i t).2-(g i s).2| ≤ (B+3*G)*|x i t-x i s| at chord
    exact (abs_sub ..).trans ((add_le_add chord γ).trans (by nlinarith only [mul_le_mul_of_nonneg_right extra (abs_nonneg (x i t-x i s))]))
  · let y := (p (N+1) t₀).2
    refine ⟨y,⟨N+1,le_rfl,t₀,ht₀,Prod.ext ((zero_iff ..).mpr hit) rfl⟩,?_⟩
    rintro v ⟨i,hi,t,ht,atV⟩
    have fast : (p i t).1 = 0 := congrArg Prod.fst atV
    have last : i = N+1 := by
      by_contra! e
      have zz := (zero_iff i t).mp fast
      exact (ne_of_gt (div_pos (pos i (by omega) t ht) rp)) zz
    subst i
    have same := phase.unique ⟨ht,fast⟩ ⟨ht₀,(zero_iff ..).mpr hit⟩
    subst t
    exact (congrArg Prod.snd atV).symm

end
end RKPilot.SmallStep.CompactFold.InnerProjection

namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical OverlapOrbit InnerProjection
noncomputable section

/-- Uniform projection through the actual section of each selected numerical
wing. The two positive upper faces and all bounds precede the datum and tableau.
The same collar graph is used for every detuning on its closed interval. -/
theorem uniform_actual_zero_section {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e,
        CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧ ∀ L ∈ Icc U.Llo U.Lhi,
          ∃ a ∈ Icc (3*U.δ/4+h*r^2/64) (3*U.δ/4+3*(h*r^2)), inward w e L a = 3*U.δ/4 ∧
            ∃ N > 0, SectionArc (F.atParam θ) J (φ J) U w d r h L C S a N := by
  obtain ⟨R,Rp,H,Hp,C,Cp,ℓ,lp,K,kp,σ,sp,U,φ,d,dp,valid,region,crit,win,dom,chooseCollar⟩ :=
    uniform_selected_jets hΩ hn F CW A₀ ℓ₀
  let B := 8*C+4+ℓ
  let gain := 16*(2*C+1)
  let Z := C*(1+B+gain)+B+3*gain+C
  have ℓp := zero_lt_one.trans_le ((le_max_left ..).trans lp.le)
  have Bp : 0 < B := by dsimp [B]; positivity
  have Gp : 0 < gain := by dsimp [gain]; positivity
  have zp : 0 < Z := by dsimp [Z]; positivity
  let R' := min R (min 1 (min (1/(C*(1+B+gain)^2)) (1/(128*K))))
  let H' := min H (min (1/2) (U.δ/24))
  have δp := valid.1
  have rp : 0 < R' := lt_min Rp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have hp : 0 < H' := lt_min Hp (lt_min (by norm_num) (by positivity))
  have rR : R' ≤ R := min_le_left ..
  refine ⟨R',rp,H',hp,Z,zp,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hJ r hr => win J hJ r ⟨hr.1,hr.2.trans rR⟩,fun r hr => dom r ⟨hr.1,hr.2.trans rR⟩,?_⟩
  intro J hJ w θ r hr h hh
  obtain ⟨S,e,c,localBounds⟩ := chooseCollar J hJ w θ r ⟨hr.1,hr.2.trans rR⟩ h ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  refine ⟨S,e,c,?_⟩
  intro L hL
  obtain ⟨overlap,arc,center,cells⟩ := localBounds L hL
  have rc := hr.2.trans (min_le_right .. : R' ≤ _)
  have r1 := rc.trans (min_le_left ..)
  have tail := rc.trans (min_le_right ..)
  have small := (le_div_iff₀ (by positivity : 0 < C*(1+B+gain)^2)).mp (tail.trans (min_le_left ..))
  have kr := (le_div_iff₀ (by positivity : 0 < 128*K)).mp (tail.trans (min_le_right ..))
  have hc := hh.2.trans (min_le_right .. : H' ≤ _)
  have mesh := (mul_le_of_le_one_right hh.1.le r1).trans (hc.trans (min_le_left ..))
  have room : 3*(h*r^2) ≤ U.δ/8 := by
    have sq : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]
    linarith only [mul_le_of_le_one_right hh.1.le sq,hc.trans (min_le_right ..)]
  exact section_of_interval hr.1 hh.1 δp sp Cp.le
    (by dsimp [B]; linarith : 1 ≤ B) (by dsimp [B]; linarith) (le_refl gain)
    (by dsimp [B]; linarith) (by linarith only [small]) mesh (by linarith only [kr]) room c overlap arc center cells

end
end RKPilot.SmallStep.CompactFold
