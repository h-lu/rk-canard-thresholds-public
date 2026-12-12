module
public import RKPilot.GeneralTableau.DotUniformTransverseShortHessian
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff
noncomputable section

/-- The selected reference is uniformly negative wherever the retained
cutoff is active. This follows from the exact tapered tangency law
on the old plateau, rather than an extra hypothesis on the path. -/
theorem actual_retained_reference_negative
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B : ℝ) (B0 : 0≤B) (valid : U.valid) :
    ∃ R ∈ Ioc (0:ℝ) 1,
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      r∈Ioc 0 R → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      ∀ z, buf.χ₁ z≠0 → Sf z≤ -(3/8:ℝ) := by
  let W := |U.Llo|+|U.Lhi|+2
  let D := (W+c.strip*B)/(U.δ/2)
  have A0 : 0≤c.strip := zero_le_one.trans c.strip_one
  have D0 : 0≤D := by have hδ := valid.1; dsimp [D,W]; positivity
  let R := min 1 (1/(8*(D+1)))
  have Rp : 0<R := by dsimp [R]; positivity
  refine ⟨R,⟨Rp,min_le_left ..⟩,?_⟩
  intro ρ F φ r d Sf hr curve ref z hz
  have r1 : r≤1 := hr.2.trans (min_le_left ..)
  have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 hr.1.le]
  have s : D*r^2≤1/8 := by
    have m : r≤1/(8*(D+1)) := hr.2.trans (min_le_right ..)
    have m' := (le_div_iff₀ (show 0<8*(D+1) by positivity)).mp m
    nlinarith only [m',mul_le_mul_of_nonneg_left r2 D0,hr.1]
  have old := (c.cut w).plateau z (buf.support₁ z hz).1
  have nz : c.χ w z≠0 := old.trans_ne one_ne_zero
  have side := ((c.cut w).support z nz).1.2
  have dx : (U.δ/2)/2≤|z.1| := by
    cases w <;> dsimp [Wing.sign] at side <;>
      linarith only [side,valid.1,le_abs_self z.1,neg_abs_le z.1]
  have lc := (buf.support₁ z hz).2.2
  have lw : |z.2|≤W := by
    have lo : U.Llo-1≤z.2 := lc.1
    have hi : z.2≤U.Lhi+1 := lc.2
    apply abs_le.mpr
    dsimp [W]
    constructor <;> linarith only [lo,hi,abs_nonneg U.Llo,abs_nonneg U.Lhi,
      neg_abs_le U.Llo,le_abs_self U.Lhi]
  have hdx : |axisPartial (1,0) Sf z|≤B := by
    have a := (axis_partial_jet (n:=5) (d:=(1,0))
      (by norm_num [Prod.norm_def]) ref.joint).2 z 0 (by decide)
    simpa [norm_iteratedFDeriv_zero] using a
  have e := canonical_tapered_reference_axial_formula valid hr.1 curve ref nz
  rw [old] at e
  have tang : z.1-r^2*z.2+2*z.1*Sf z+r^2*Sf z*axisPartial (1,0) Sf z=0 := by
    cases w <;> simp only [Wing.sign] at e ⊢
    · linear_combination e
    · linear_combination -e
  have h := canonical_bridge_reference_center (sq_nonneg r) (half_pos valid.1)
    A0 B0 dx lw (ref.strip z) hdx tang
  linarith only [(abs_le.mp (h.trans s)).2]

/-- The previously constructed, saturated ambient flow agrees with the
physical divided field on its normal strip; its existing travel
bound also keeps the exact re-centered output in a uniform wider
normal strip for positive and negative short time. -/
theorem retained_ambient_transverse_stay
    {w : Wing} {ν κ H K γ B : ℝ} {χ Sf : Plane→ℝ} {sat : ℝ→ℝ}
    {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (K0 : 0≤K) (B0 : 0≤B) (reg : boundedJointJet 6 B Sf)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    {h : ℝ} (hp : 0<h) (hH : h≤H) (small : (1+B)*K*h≤1) :
    ∀ p : State, |p.2|≤1 → ∀ t∈Icc (-h) h,
      |(g (p.1,p.2+Sf p.1) t).2-Sf (g (p.1,p.2+Sf p.1) t).1|≤2 := by
  have sl (x y : Plane) : |Sf y-Sf x|≤B*‖y-x‖ := by
    apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>reg.1.differentiable (by decide) u)
      (fun u _=>by rw [←norm_iteratedFDeriv_one]; exact reg.2 u 1 (by decide))
      (mem_univ _) (mem_univ _)
  intro p ps t ht
  let z : State := (p.1,p.2+Sf p.1)
  let v := g z t
  have ht' : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,hH,hp],by linarith only [ht.2,hH,hp]⟩
  have t1 : |t|≤h := abs_le.mpr ht
  have a := (norm_snd_le (v-z)).trans (flow.short.travel z t ht')
  have x := (norm_fst_le (v-z)).trans (flow.short.travel z t ht')
  change |v.2-z.2|≤K*|t| at a
  change ‖v.1-z.1‖≤K*|t| at x
  have b := (sl z.1 v.1).trans (mul_le_mul_of_nonneg_left x B0)
  have c := abs_sub (v.2-z.2) (Sf v.1-Sf z.1)
  have d := abs_add_le ((v.2-z.2)-(Sf v.1-Sf z.1)) p.2
  have e : ((v.2-z.2)-(Sf v.1-Sf z.1))+p.2=v.2-Sf v.1 := by dsimp [z]; ring
  rw [e] at d
  change |v.2-Sf v.1|≤2
  exact d.trans (by nlinarith only [c,d,a,b,ps,
    mul_le_mul_of_nonneg_left t1 (show 0≤(1+B)*K by positivity),small])

set_option maxHeartbeats 3000000 in
/-- The actual retained ambient time-map data needs no additional
negativity, strip-admission or field-jet assumptions. The axial
increment derivative inherits the sharp h*r² scaling on the entire
strict initial strip. -/
theorem actual_selected_ambient_short_time_estimates
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B : ℝ) (B0 : 0≤B) (valid : U.valid) :
    ∃ R∈Ioc (0:ℝ) 1, ∃ Q≥(1:ℝ),
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      r∈Ioc 0 R → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      ∀ {H K γ h : ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane},
      0≤K → 0<h → h≤H → (1+B)*K*h≤1 → 12*h*Q≤1 →
      AmbientTimeData w (r^2) c.κ H K γ buf.χ₁ Sf sat g refg →
      let V := {p : State | |p.2|<1}
      let G := fun (p : State) (t : ℝ)=>g (p.1,p.2+Sf p.1) t
      let Ψ := fun p=>((G p h).1,(G p h).2-Sf (G p h).1)
      let A := fun p=>(G p h).1.1-p.1.1
      (∀ p∈V, ContDiffAt ℝ 2 Ψ p ∧ ‖fderiv ℝ A p‖≤2*h*(r^2*Q)) ∧
      ∀ p∈V, ∀ q∈V,
        ‖iteratedFDeriv ℝ 2 Ψ p-iteratedFDeriv ℝ 2 Ψ q‖≤240*h*Q*‖p-q‖ := by
  obtain ⟨R,rR,neg⟩ := actual_retained_reference_negative c buf B B0 valid
  obtain ⟨Q,Q1,est⟩ := actual_ambient_path_transverse_short_hessian c buf B (3/8) 2 (by norm_num) (by norm_num)
  refine ⟨R,rR,Q,Q1,?_⟩
  intro ρ F φ r d Sf hr curve ref H K γ h sat g refg K0 hp hH move small flow
  let V := {p : State | |p.2|<1}
  let G := fun (p : State) (t : ℝ)=>g (p.1,p.2+Sf p.1) t
  have op : IsOpen V := isOpen_lt continuous_snd.abs continuous_const
  have stay := retained_ambient_transverse_stay K0 B0 ref.joint flow hp hH move
  have ini (p : State) (_ : p∈V) : G p 0=(p.1,p.2+Sf p.1) := flow.short.initial _
  have ode (p : State) (ps : p∈V) (t : ℝ) (ht : t∈Icc (-h) h) :
      HasDerivAt (G p) (dividedAmbientRate w (r^2) c.κ buf.χ₁ Sf (G p t)) t := by
    apply flow.exactRate
    · change |p.2+Sf p.1-Sf p.1|≤1
      rw [add_sub_cancel_right]
      exact (show |p.2|<1 from ps).le
    · exact ⟨by linarith only [ht.1,hH,hp],by linarith only [ht.2,hH,hp]⟩
  obtain ⟨reg,bounds⟩ := est valid ⟨hr.1,hr.2.trans rR.2⟩ curve ref (neg hr curve ref)
    hp small op ini ode (fun p ps t ht => stay p (show |p.2|<1 from ps).le t ht)
  have ht : h∈Icc (-h) h := ⟨by linarith,le_rfl⟩
  dsimp only
  refine ⟨fun p ps=>⟨reg p ps,?_⟩,fun p ps q qs=>(bounds p ps q qs).2.1⟩
  let A := fun p=>(G p h).1.1-p.1.1
  change ‖fderiv ℝ A p‖≤_
  have j : ContDiffAt ℝ 2 A p := by
    let T : State→State := fun u=>((G u h).1,(G u h).2-Sf (G u h).1)
    have j' : ContDiffAt ℝ 2 T p := reg p ps
    have plane : ContDiffAt ℝ 2 (fun u : State => (T u).1) p :=
      (show ContDiff ℝ 2 (Prod.fst : State→Plane) from contDiff_fst).contDiffAt.comp p j'
    have first : ContDiffAt ℝ 2 (fun u=>(G u h).1.1) p :=
      (show ContDiff ℝ 2 (Prod.fst : Plane→ℝ) from contDiff_fst).contDiffAt.comp p plane
    exact first.sub ((contDiff_fst.comp contDiff_fst).contDiffAt)
  apply (j.differentiableAt (by decide)).hasFDerivAt.le_of_lip' (by positivity)
  filter_upwards [op.mem_nhds ps] with q qs
  simpa only [A,Real.norm_eq_abs,abs_of_pos hp] using (bounds q qs p ps).2.2 h ht
