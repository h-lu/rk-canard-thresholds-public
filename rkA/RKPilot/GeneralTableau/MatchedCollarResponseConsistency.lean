module
public import RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! A two-parameter expansion of the literal RK residual. The two
parameters are the time step and the height perturbation; they are
identified only after Taylor expansion in time. Compactness gives
uniformity on the completed detuning-zero slice at each fixed radius
and tableau, not uniformity in the radius. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Smooth dependence of the *actual* physical RK stage selector in a
neighbourhood of zero signed time and an interior physical point. -/
theorem boxOutput_joint_zero_germ {n : ℕ} {T : Table n} {V : Plane→Plane}
    {q : Plane} {d B K : ℝ} (hq : ‖q‖<d) (K0 : 0≤K)
    (row : A06.RowBound T.1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d → ‖V p-V u‖≤K*‖p-u‖)
    (reg : ContDiffAt ℝ ω V q) :
    ContDiffAt ℝ ω (fun p : ℝ × Plane =>
      stepOutput T.2.1 V p.1 p.2 (boxStages T V d p.1 p.2)) (0,q) := by
  let s₀ := fun _ : Fin n => q
  have sn : ‖s₀‖<d := ((pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr (fun _ => le_rfl)).trans_lt hq
  have rows₀ : Stages T.1 V 0 q s₀ := by intro i; simp [s₀]
  obtain ⟨_,g,hg,g0,out,germ⟩ := stage_germ sn rows₀ K0 row lip (by simp) (fun _ => reg)
  have sm : ∀ᶠ p : ℝ × Plane in 𝓝 (0,q), |p.1| * B*K≤1/2 :=
    (((continuous_fst.abs.mul continuous_const).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp : |(0:ℝ)| * B*K<1/2)).mono fun _ hp => hp.le
  have inside : ∀ᶠ p in 𝓝 ((0:ℝ),q), ‖g p‖<d :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (g0 ▸ sn)
  have eq : (fun p : ℝ × Plane => stepOutput T.2.1 V p.1 p.2 (boxStages T V d p.1 p.2)) =ᶠ[𝓝 (0,q)]
      (fun p => stepOutput T.2.1 V p.1 p.2 (g p)) := by
    filter_upwards [sm,inside,germ] with p hs hi hr
    have stage : boxStages T V d p.1 p.2=g p :=
      boxStages_eq hi hr.1 (fun u hu ru => by
        have con := update_contraction (p:=p) K0 row lip hs hu.le hi.le
        rw [show stageUpdate T.1 V p u=u from (funext ru).symm,
          show stageUpdate T.1 V p (g p)=g p from (funext hr.1).symm] at con
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [con])))
    rw [stage]
  exact out.congr_of_eventuallyEq eq

private theorem canonical_field_reg {ρ : Radii} (ν : ℝ) :
    ContDiff ℝ ω (vector (canonicalDatum ρ) ν 0) := by
  rw [funext (canonical_vector (ρ:=ρ) ν 0)]
  fun_prop

private theorem canonical_field_lip {ρ : Radii} (ν d : ℝ) :
    ∃ K≥(0:ℝ), ∀ p u, ‖p‖≤d → ‖u‖≤d →
      ‖vector (canonicalDatum ρ) ν 0 p-vector (canonicalDatum ρ) ν 0 u‖≤K*‖p-u‖ := by
  let V := vector (canonicalDatum ρ) ν 0
  have reg : ContDiff ℝ ω V := canonical_field_reg ν
  obtain ⟨K,bd⟩ := (isCompact_closedBall (0:Plane) d).bddAbove_image
    (reg.continuous_fderiv (by decide)).norm.continuousOn
  refine ⟨max 0 K,le_max_left ..,fun p u hp hu => ?_⟩
  have h := (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le (C:=max 0 K)
    (fun z _ => reg.differentiable (by decide) z)
    (fun z hz => (bd (mem_image_of_mem _ hz)).trans (le_max_right ..))
    (by simpa using hu) (by simpa using hp)
  exact h

private theorem finite_row_bound {n : ℕ} (T : Table n) : ∃ B, A06.RowBound T.1 B := by
  refine ⟨∑ i, ∑ j, |T.1 i j|,fun i => ?_⟩
  exact Finset.single_le_sum (f:=fun i => ∑ j, |T.1 i j|) (fun _ _ => by positivity) (Finset.mem_univ i)

def secondTime (f : ℝ × Plane→ℝ) (z : ℝ × Plane) : ℝ :=
  iteratedDeriv 2 (fun t => f (t,z.2)) z.1

private def timePartial (f : ℝ × Plane→ℝ) (z : ℝ × Plane) : ℝ :=
  fderiv ℝ f z (1,0)

private theorem timePartial_eq {f : ℝ × Plane→ℝ} {p : Plane} {t : ℝ}
    (reg : DifferentiableAt ℝ f (t,p)) :
    deriv (fun s => f (s,p)) t=timePartial f (t,p) := by
  exact (reg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).deriv

private theorem timePartial_regular {f : ℝ × Plane→ℝ} {z : ℝ × Plane}
    {n : ℕ} (reg : ContDiffAt ℝ (↑(n+1):ℕ∞ω) f z) :
    ContDiffAt ℝ (↑n:ℕ∞ω) (timePartial f) z :=
  (ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ × Plane)).contDiff.contDiffAt.comp _
    (reg.fderiv_right (by simp))

private theorem secondTime_eq {f : ℝ × Plane→ℝ} {z : ℝ × Plane}
    (reg : ContDiffAt ℝ 2 f z) : secondTime f z=timePartial (timePartial f) z := by
  rcases z with ⟨t,p⟩
  have reg' : ContDiffAt ℝ 1 (timePartial f) (t,p) := timePartial_regular (n:=1) reg
  have eq : deriv (fun s => f (s,p)) =ᶠ[𝓝 t] fun s => timePartial f (s,p) := by
    have cont : Continuous (fun s : ℝ => (s,p)) := continuous_id.prodMk continuous_const
    have ev := (cont.continuousAt (x:=t)).tendsto.eventually (reg.eventually (by decide))
    exact ev.mono fun s hs => timePartial_eq (hs.differentiableAt (by decide))
  unfold secondTime
  rw [iteratedDeriv_succ,iteratedDeriv_one,eq.deriv_eq]
  exact timePartial_eq (reg'.differentiableAt (by decide))

private theorem secondTime_continuous {f : ℝ × Plane→ℝ} {z : ℝ × Plane}
    (reg : ContDiffAt ℝ 2 f z) : ContinuousAt (secondTime f) z := by
  have a : ContDiffAt ℝ 1 (timePartial f) z := timePartial_regular (n:=1) reg
  have b : ContDiffAt ℝ 0 (timePartial (timePartial f)) z := timePartial_regular (n:=0) a
  exact b.continuousAt.congr (reg.eventually (by decide) |>.mono fun _ h => (secondTime_eq h).symm)

/-- Uniform two-time Taylor estimate on a compact base. Only the
second derivative at zero time and zero height perturbation is used
in the quadratic term; the linear term retains the perturbation. -/
theorem compact_parameter_time_expansion {f : ℝ × Plane→ℝ} {I : Set ℝ}
    (compact : IsCompact I) (reg : ∀ x∈I, ContDiffAt ℝ 2 f (0,(0,x))) :
    ∀ ε>0, ∃ t₀>0, ∀ h k, |h|≤t₀ → |k|≤t₀ → ∀ x∈I,
      |f (h,(k,x))-f (0,(k,x))-h*deriv (fun t => f (t,(k,x))) 0-
        h^2/2*secondTime f (0,(0,x))|≤ε*h^2 := by
  intro ε ep
  let sec := secondTime f
  let anchor := fun x : ℝ => ((0:ℝ),((0:ℝ),x))
  let K := anchor '' I
  have ac : Continuous anchor := by dsimp [anchor]; fun_prop
  have kc : IsCompact K := compact.image ac
  let G := {z : ℝ × Plane | ContDiffAt ℝ 2 f z ∧ |sec z-sec (anchor z.2.2)|<ε}
  have sub : K⊆interior G := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_interior_iff_mem_nhds]
    have rg := reg x hx
    have d1 : ContinuousAt sec (anchor x) := secondTime_continuous rg
    have arg : Continuous (fun z : ℝ × Plane => anchor z.2.2) := ac.comp (continuous_snd.comp continuous_snd)
    have d2 : ContinuousAt (fun z : ℝ × Plane => sec (anchor z.2.2)) (anchor x) := by
      change ContinuousAt (sec ∘ (fun z : ℝ × Plane => anchor z.2.2)) (anchor x)
      exact d1.comp_of_eq (f:=fun z : ℝ × Plane => anchor z.2.2) (arg.continuousAt (x:=anchor x)) rfl
    have en : ∀ᶠ z in 𝓝 (anchor x), |sec z-sec (anchor z.2.2)|<ε :=
      (d1.sub d2).abs.eventually_lt continuousAt_const (by simpa [anchor] using ep)
    exact (rg.eventually (by decide)).and en
  obtain ⟨η,ηp,near⟩ := kc.exists_thickening_subset_open isOpen_interior sub
  let t₀ := η/2
  refine ⟨t₀,half_pos ηp,?_⟩
  intro h k hh hk x hx
  have near_reg (t : ℝ) (ht : |t|≤t₀) :
      ContDiffAt ℝ 2 f (t,(k,x)) ∧ |sec (t,(k,x))-sec (anchor x)|<ε := by
    have mem : (t,(k,x))∈thickening η K := by
      apply mem_thickening_iff.mpr
      refine ⟨anchor x,mem_image_of_mem anchor hx,?_⟩
      rw [Prod.dist_eq,Prod.dist_eq]; simp only [anchor,Real.dist_eq,sub_zero,sub_self,abs_zero]
      have b : max |t| (max |k| 0)≤t₀ := max_le ht (max_le hk (half_pos ηp).le)
      exact b.trans_lt (half_lt_self ηp)
    exact interior_subset (near mem)
  let g := fun t : ℝ => f (t,(k,x))-t^2/2*sec (anchor x)
  have poly2 (t : ℝ) : iteratedDeriv 2 (fun u : ℝ => u^2/2*sec (anchor x)) t =
      sec (anchor x) := by
    have e : ∀ u : ℝ, deriv (fun u : ℝ => u^2/2*sec (anchor x)) u=u*sec (anchor x) := by
      intro u
      have hp := (((hasDerivAt_id u).fun_pow 2).div_const 2).mul_const (sec (anchor x))
      have eq : HasDerivAt (fun u : ℝ => u^2/2*sec (anchor x)) (u*sec (anchor x)) u := by
        convert hp using 1
        · rfl
        · change u*sec (anchor x)=(2:ℝ)*u^1*1/2*sec (anchor x)
          ring
      exact eq.deriv
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext e]
    exact ((hasDerivAt_id t).mul_const (sec (anchor x))).deriv.trans (one_mul _)
  have greg (t : ℝ) (ht : t∈Icc (-t₀) t₀) :
      ContDiffAt ℝ 2 g t ∧ ‖iteratedDeriv 2 g t‖≤ε := by
    have ht' : |t|≤t₀ := abs_le.mpr ht
    have rg : ContDiffAt ℝ 2 (fun u => f (u,(k,x))) t :=
      (near_reg t ht').1.comp t (contDiffAt_id.prodMk contDiffAt_const)
    have rp : ContDiffAt ℝ 2 (fun u : ℝ => u^2/2*sec (anchor x)) t := by fun_prop
    refine ⟨rg.sub rp,?_⟩
    rw [show g=(fun u : ℝ => f (u,(k,x))-u^2/2*sec (anchor x)) from rfl,
      iteratedDeriv_fun_sub rg rp,poly2,Real.norm_eq_abs]
    exact (near_reg t ht').2.le
  have bd := taylor_mean_remainder_abs (n:=1) (half_pos ηp) ep.le greg hh
  have zero : g 0=f (0,(k,x)) := by simp [g]
  have one : deriv g 0=deriv (fun t => f (t,(k,x))) 0 := by
    have rg : DifferentiableAt ℝ (fun u => f (u,(k,x))) 0 :=
      ((near_reg 0 (by rw [abs_zero]; exact (half_pos ηp).le)).1.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
    have poly : HasDerivAt (fun u : ℝ => u^2/2*sec (anchor x)) 0 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).fun_pow 2).div_const 2).mul_const (sec (anchor x))
    exact (rg.hasDerivAt.sub poly).deriv.trans (sub_zero _)
  rw [Real.norm_eq_abs] at bd
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,iteratedDeriv_zero,iteratedDeriv_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,pow_zero,pow_one,
    zero_add,smul_eq_mul,div_one,zero,one] at bd
  rw [show |h|^(1+1)=h^2 by norm_num [sq_abs]] at bd
  rw [show g h-(f (0,(k,x))+h*deriv (fun t => f (t,(k,x))) 0)=
    f (h,(k,x))-f (0,(k,x))-h*deriv (fun t => f (t,(k,x))) 0-h^2/2*secondTime f (0,(0,x)) by
      dsimp [g,sec,anchor]; ring] at bd
  exact bd


def responseTrial (Sf V : Plane→ℝ) (k : ℝ) (z : Plane) : ℝ := Sf z+k*V z

private theorem trial_partial {Sf V : Plane→ℝ} (sf : Differentiable ℝ Sf) (vr : Differentiable ℝ V)
    (k : ℝ) (z : Plane) : axisPartial (1,0) (responseTrial Sf V k) z=
      axisPartial (1,0) Sf z+k*axisPartial (1,0) V z := by
  have e := ((sf z).hasFDerivAt.add ((vr z).hasFDerivAt.const_smul k)).fderiv
  change fderiv ℝ (responseTrial Sf V k) z=_ at e
  unfold axisPartial
  rw [e]
  rfl

private theorem parabola_local {φ : ℝ→ℝ} {δ x : ℝ}
    (parabola : ∀ t, |t|≤3*δ → φ t=t^2) (hx : |x|<3*δ) :
    ContDiffAt ℝ ω φ x := by
  have eq : φ =ᶠ[𝓝 x] (fun t : ℝ => t^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with t ht
    exact parabola t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
  exact (show ContDiffAt ℝ ω (fun t : ℝ => t^2) x by fun_prop).congr_of_eventuallyEq eq

/-- Room in the physical stage box for the entire actual cutoff,
including a small height perturbation. This uses the unchanged
critical collar endpoint and the physical parabola buffer. -/
theorem canonical_response_chart_room {φ : ℝ→ℝ} {δ d ν A : ℝ}
    (δp : 0<δ) (νp : 0<ν) (room : ‖((2*δ,(2*δ)^2):Plane)‖<d/2)
    (parabola : ∀ t, |t|≤3*δ → φ t=t^2)
    (small : ν*(A+1)≤d/8) :
    ∀ x v, |x|≤5*δ/2 → |v|≤A+1 → ‖chartInput φ ν v (x,0)‖<d := by
  intro x v hx hv
  have b1 : 2*δ<d/2 := by
    have b := norm_fst_le ((2*δ,(2*δ)^2):Plane)
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*δ)] at b
    exact b.trans_lt room
  have b2 : (2*δ)^2<d/2 := by
    have b := norm_snd_le ((2*δ,(2*δ)^2):Plane)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at b
    exact b.trans_lt room
  have x2 : x^2≤(5*δ/2)^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [chartInput,liftHeight,parabola _ (by linarith only [hx,δp]),Prod.norm_def,max_lt_iff]
  constructor
  · rw [Real.norm_eq_abs]; linarith only [b1,hx,δp]
  · rw [Real.norm_eq_abs]
    calc |x^2+ν*v| ≤ |x^2|+|ν*v| := abs_add_le ..
      _ ≤ x^2+ν*(A+1) := by rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos νp]; gcongr
      _ < d := by nlinarith only [x2,b2,small,δp]

private theorem trial_joint_regular {ρ : Radii} {n : ℕ} {T : Table n} {w : Wing}
    {φ : ℝ→ℝ} {χ Sf V : Plane→ℝ} {ν κ d δ x B K : ℝ}
    (hx : |x|<3*δ) (parabola : ∀ t, |t|≤3*δ → φ t=t^2)
    (hq : ‖chartInput φ ν (Sf (x,0)) (x,0)‖<d)
    (cut : ContDiff ℝ ∞ χ) (sf : ContDiff ℝ 2 Sf) (vr : ContDiff ℝ 2 V)
    (K0 : 0≤K) (row : A06.RowBound (oriented T w).1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d →
      ‖vector (canonicalDatum ρ) ν 0 p-vector (canonicalDatum ρ) ν 0 u‖≤K*‖p-u‖) :
    ContDiffAt ℝ 2 (fun z : ℝ × Plane =>
      completedGraphResidual T (canonicalDatum ρ) φ w d ν κ χ
        (responseTrial Sf V z.2.1) (z.2.2,0) z.1) (0,(0,x)) := by
  let z₀ : ℝ × Plane := (0,(0,x))
  let base := fun z : ℝ × Plane => (z.2.2,(0:ℝ))
  let g := fun z : ℝ × Plane => responseTrial Sf V z.2.1 (base z)
  let q := fun z : ℝ × Plane => chartInput φ ν (g z) (base z)
  let arg := fun z : ℝ × Plane => (w.sign*z.1,q z)
  have baseR : ContDiff ℝ 2 base := by dsimp [base]; fun_prop
  have gR : ContDiff ℝ 2 g := by
    unfold g responseTrial
    exact (sf.comp baseR).add ((contDiff_fst.comp contDiff_snd).mul (vr.comp baseR))
  have φr : ContDiffAt ℝ 2 φ x := (parabola_local parabola hx).of_le (by decide)
  have φg : ContDiffAt ℝ 2 (fun z : ℝ × Plane => φ z.2.2) z₀ :=
    φr.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
  have qR : ContDiffAt ℝ 2 q z₀ := by
    unfold q chartInput liftHeight
    exact (contDiffAt_snd.comp z₀ contDiffAt_snd).prodMk (φg.add (contDiffAt_const.mul gR.contDiffAt))
  have argR : ContDiffAt ℝ 2 arg z₀ :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk qR
  have q0 : q z₀=chartInput φ ν (Sf (x,0)) (x,0) := by simp [q,g,base,z₀,responseTrial]
  have arg0 : arg z₀=(0,chartInput φ ν (Sf (x,0)) (x,0)) := by simp [arg,z₀,q0]
  let raw := fun z : ℝ × Plane => chartOutput (oriented T w) (canonicalDatum ρ)
    φ d ν (w.sign*z.1) (g z) (base z)
  have rr : ContDiffAt ℝ 2 raw z₀ := by
    let O := fun p : ℝ × Plane => stepOutput (oriented T w).2.1 (vector (canonicalDatum ρ) ν 0)
      p.1 p.2 (boxStages (oriented T w) (vector (canonicalDatum ρ) ν 0) d p.1 p.2)
    have j : ContDiffAt ℝ 2 O (arg z₀) := by
      rw [arg0]
      exact (boxOutput_joint_zero_germ hq K0 row lip (canonical_field_reg (ρ:=ρ) ν).contDiffAt).of_le (by decide)
    have eq : raw=O ∘ arg := by
      funext z
      simp [raw,O,arg,q,base,chartOutput,chartStages]
    rw [eq]
    exact j.comp z₀ argR
  have raw0 : raw z₀=chartInput φ ν (Sf (x,0)) (x,0) := by
    simp [raw,chartOutput,stepOutput,g,base,z₀,responseTrial]
  have rawx : (raw z₀).1=x := by rw [raw0]; rfl
  have read : ContDiffAt ℝ 2 (fun z => dividedHeight φ ν (raw z)) z₀ := by
    unfold dividedHeight
    exact (rr.snd.sub ((rawx.symm ▸ φr : ContDiffAt ℝ 2 φ (raw z₀).1).comp z₀ rr.fst)).div_const ν
  let dest := fun z : ℝ × Plane => (z.2.2+χ (base z)*((raw z).1-z.2.2),(0:ℝ))
  have cR : ContDiff ℝ 2 (χ ∘ base) := (cut.of_le (by simp)).comp baseR
  have destR : ContDiffAt ℝ 2 dest z₀ := by
    have xR : ContDiffAt ℝ 2 (fun z : ℝ × Plane => z.2.2) z₀ :=
      contDiffAt_snd.comp z₀ contDiffAt_snd
    exact (xR.add (cR.contDiffAt.mul (rr.fst.sub xR))).prodMk contDiffAt_const
  have targetR : ContDiffAt ℝ 2 (fun z : ℝ × Plane => responseTrial Sf V z.2.1 (dest z)) z₀ := by
    unfold responseTrial
    exact (sf.contDiffAt.comp z₀ destR).add
      ((contDiffAt_fst.comp z₀ contDiffAt_snd).mul (vr.contDiffAt.comp z₀ destR))
  have midR : ContDiffAt ℝ 2 (fun z : ℝ × Plane => (1-χ (base z))*(1-κ*z.1)*g z) z₀ :=
    ((contDiffAt_const.sub cR.contDiffAt).mul
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst))).mul gR.contDiffAt
  exact ((cR.contDiffAt.mul read).add midR).sub targetR

set_option maxHeartbeats 1200000 in
/-- The actual RK residual of the corrected trial has uniformly small
quadratic remainder on the entire detuning-zero slice at fixed ν and T.
This is the first-variation trial, not the order-two matched correction
in StatementA. -/
theorem canonical_response_trial_residual {ρ : Radii} {n : ℕ} {T : Table n} {w : Wing}
    {φ : ℝ→ℝ} {χ Sf V : Plane→ℝ} {U : Uniform} {K ν κ d A B C : ℝ}
    (valid : U.valid) (cut : ChartCutoff U w χ K) (νp : 0<ν) (κp : 0<κ) (C0 : 0≤C)
    (ord : orderTwo T) (parabola : ∀ t, |t|≤3*U.δ → φ t=t^2)
    (room : ∀ x v, |x|≤5*U.δ/2 → |v|≤A+1 → ‖chartInput φ ν v (x,0)‖<d)
    (sf : boundedJointJet 6 B Sf) (vr : boundedJointJet 4 C V)
    (strip : ∀ z, |Sf z|≤A) (exterior : ∀ z, χ z=0 → Sf z=0)
    (tangent : ∀ x, responseDamping w ν κ χ Sf (x,0)*Sf (x,0)=χ (x,0)*w.sign*x)
    (pde : ∀ z, responseBase w ν χ Sf z*axisPartial (1,0) V z+
      responseDamping w ν κ χ Sf z*V z=responseForcing w ν χ Sf z) :
    ∀ ε>0, ∃ H>0, ∀ h∈Ioc 0 H, ∀ x : ℝ,
      |responseTrial Sf V h (x,0)|≤A+1/4 ∧
      |completedGraphResidual T (canonicalDatum ρ) φ w d ν κ χ
        (responseTrial Sf V h) (x,0) h|≤ε*h^2 := by
  let I := Icc (-(5*U.δ/2)) (5*U.δ/2)
  let R := fun z : ℝ × Plane => completedGraphResidual T (canonicalDatum ρ) φ w d ν κ χ
    (responseTrial Sf V z.2.1) (z.2.2,0) z.1
  obtain ⟨Kb,Kb0,lip⟩ := canonical_field_lip (ρ:=ρ) ν d
  obtain ⟨Bb,row⟩ := finite_row_bound (oriented T w)
  have v0 (z : Plane) : |V z|≤C := by simpa [norm_iteratedFDeriv_zero] using vr.2 z 0 (by decide)
  have v1 (z : Plane) : |axisPartial (1,0) V z|≤C := by
    have j := axis_partial_jet (n:=3) (d:=(1,0)) (by norm_num [Prod.norm_def]) vr
    simpa [norm_iteratedFDeriv_zero] using j.2 z 0 (by decide)
  have Rreg (x : ℝ) (hx : x∈I) : ContDiffAt ℝ 2 R (0,(0,x)) := by
    have hx' := abs_le.mpr hx
    exact trial_joint_regular (by linarith only [hx',valid.1]) parabola
      (room x (Sf (x,0)) hx' ((strip _).trans (by linarith)))
      cut.smooth (sf.1.of_le (by decide)) (vr.1.of_le (by decide)) Kb0 row lip
  intro ε ep
  obtain ⟨H₀,Hp,expansion⟩ := compact_parameter_time_expansion (I:=I) (f:=R)
    isCompact_Icc Rreg (ε/2) (half_pos ep)
  let H := min H₀ (min (1/(4*(C+1))) (ε/(2*(ν*C^2+1))))
  have Hpos : 0<H := lt_min Hp (lt_min (by positivity) (by positivity))
  refine ⟨H,Hpos,fun h hh x => ?_⟩
  have h0 := hh.1
  have hle : h≤H₀ := hh.2.trans (min_le_left ..)
  have bh := (le_div_iff₀ (by positivity : 0<4*(C+1))).mp
    (hh.2.trans ((min_le_right ..).trans (min_le_left ..) : H≤1/(4*(C+1))))
  have band : |responseTrial Sf V h (x,0)|≤A+1/4 := by
    unfold responseTrial
    calc _ ≤ |Sf (x,0)|+|h*V (x,0)| := abs_add_le ..
      _ ≤ A+h*C := by rw [abs_mul,abs_of_pos h0]; exact add_le_add (strip _) (mul_le_mul_of_nonneg_left (v0 _) h0.le)
      _ ≤ _ := by nlinarith only [bh,h0]
  refine ⟨band,?_⟩
  by_cases hz : χ (x,0)=0
  · have sv := exterior _ hz
    have vl := pde (x,0)
    simp [responseBase,responseDamping,responseForcing,responseRawQuadratic,hz] at vl
    have vv : V (x,0)=0 := vl.resolve_left κp.ne'
    have eq : responseTrial Sf V h (x,0)=0 := by simp [responseTrial,sv,vv]
    simp [completedGraphResidual,hz,eq]
    positivity
  have xb : |x|≤5*U.δ/2 := (cut.support _ hz).1.1
  have hx : x∈I := abs_le.mp xb
  have xb' : |x|<3*U.δ := by linarith only [xb,valid.1]
  have ⟨φ0,φ1,φ2⟩ := canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ) (fun t ht => by
    rw [canonical_parts,parabola t ht]; simp) xb'
  have curve : ContDiffAt ℝ 2 φ x := (parabola_local parabola xb').of_le (by decide)
  have graphR (k : ℝ) : ContDiff ℝ 2 (responseTrial Sf V k) :=
    (sf.1.of_le (by decide)).add (contDiff_const.mul (vr.1.of_le (by decide : (2:ℕ∞ω)≤4)))
  have jet (k : ℝ) (b : |responseTrial Sf V k (x,0)|≤A+1) :
      TimeJet2 (fun t => R (t,(k,x))) 0
        (transitionTangentDefect (canonicalDatum ρ) φ w ν κ χ (responseTrial Sf V k) (x,0))
        (2*transitionQuadratic (canonicalDatum ρ) φ w ν χ (responseTrial Sf V k) (x,0)) := by
    apply completed_graph_residual_jet ord νp (room x _ xb b) Kb0 row
    · simpa only [mul_zero] using lip
    · simpa only [mul_zero] using (canonical_field_reg (ρ:=ρ) ν).contDiffAt
    · exact curve
    · exact slice_reg_two (graphR k).contDiffAt
  have j0 : TimeJet2 (fun t => R (t,(0,x))) 0
      (transitionTangentDefect (canonicalDatum ρ) φ w ν κ χ Sf (x,0))
      (2*responseForcing w ν χ Sf (x,0)) := by
    have e : responseTrial Sf V 0=Sf := by funext z; simp [responseTrial]
    have j := jet 0 (by rw [e]; exact (strip _).trans (by linarith))
    rw [e,canonical_quadratic_slice νp (sf.1.of_le (by decide)) φ0 φ1 φ2] at j
    exact j
  have jh := jet h (band.trans (by linarith))
  have first : deriv (fun t => R (t,(h,x))) 0=
      -h*responseForcing w ν χ Sf (x,0)+h^2*ν*w.sign*χ (x,0)*V (x,0)*axisPartial (1,0) V (x,0) := by
    rw [jh.first]
    unfold transitionTangentDefect
    rw [canonical_blended_slice νp φ0 φ1,
      slice_deriv_eq ((graphR h).differentiable (by decide) (x,0))]
    change χ (x,0)*w.sign*x*(1+2*responseTrial Sf V h (x,0))-
      (1-χ (x,0))*κ*responseTrial Sf V h (x,0)-
      axisPartial (1,0) (responseTrial Sf V h) (x,0)*
        (-ν*w.sign*χ (x,0)*responseTrial Sf V h (x,0))=_
    rw [trial_partial (sf.1.differentiable (by decide)) (vr.1.differentiable (by decide))]
    have tan := tangent x
    have eq := pde (x,0)
    unfold responseBase responseDamping at eq tan
    unfold responseTrial
    linear_combination -tan-h*eq
  have second : secondTime R (0,(0,x))=2*responseForcing w ν χ Sf (x,0) := j0.second
  have est := expansion h h (by rw [abs_of_pos h0]; exact hle)
    (by rw [abs_of_pos h0]; exact hle) x hx
  rw [jh.value,sub_zero,first,second] at est
  let X := ν*w.sign*χ (x,0)*V (x,0)*axisPartial (1,0) V (x,0)
  have e : R (h,(h,x))-h*(-h*responseForcing w ν χ Sf (x,0)+
      h^2*ν*w.sign*χ (x,0)*V (x,0)*axisPartial (1,0) V (x,0))-
      h^2/2*(2*responseForcing w ν χ Sf (x,0))=R (h,(h,x))-h^3*X := by dsimp [X]; ring
  rw [e] at est
  have Xb : |X|≤ν*C^2 := by
    have sq : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
    rw [show X=ν*w.sign*χ (x,0)*V (x,0)*axisPartial (1,0) V (x,0) from rfl,
      abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos νp,sq,mul_one,abs_of_nonneg (cut.range _).1]
    have b : ν*χ (x,0)≤ν := (mul_le_mul_of_nonneg_left (cut.range _).2 νp.le).trans_eq (mul_one _)
    rw [pow_two]
    calc _ ≤ ν*|V (x,0)| * |axisPartial (1,0) V (x,0)| := by gcongr
         _ ≤ ν*C*C := by gcongr <;> first | exact v0 _ | exact v1 _
         _ = _ := by ring
  have small := (le_div_iff₀ (by positivity : 0<2*(ν*C^2+1))).mp
    (hh.2.trans ((min_le_right ..).trans (min_le_right ..) : H≤ε/(2*(ν*C^2+1))))
  change |R (h,(h,x))|≤ε*h^2
  calc |R (h,(h,x))| = |R (h,(h,x))-h^3*X+h^3*X| := by rw [sub_add_cancel]
    _ ≤ |R (h,(h,x))-h^3*X|+|h^3*X| := abs_add_le ..
    _ ≤ ε/2*h^2+h^3*(ν*C^2) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg h0.le 3)]
      exact add_le_add est (mul_le_mul_of_nonneg_left Xb (pow_nonneg h0.le 3))
    _ ≤ ε*h^2 := by
      have b : h*ν*C^2≤ε/2 := by nlinarith only [small,h0]
      nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg h)]

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
