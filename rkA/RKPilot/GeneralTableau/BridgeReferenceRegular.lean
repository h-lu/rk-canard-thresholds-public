module
public import RKPilot.GeneralTableau.BridgeMixedExcess
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The joint centered chart Hessian through the removable reference at the fold. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ}

/-- Divide the two vanishing functions q and φ' by x separately. Their
analytic divided differences extend to zero, where the denominator is
still at least one. This identifies the actual limit in continuedReference. -/
theorem continued_reference_regular {δ x L : ℝ} (hx : |x| < δ)
    (curve : ∀ s, |s| < δ → ContDiffAt ℝ ω φ s)
    (field : ∀ s, |s| < δ → ContDiffAt ℝ ω (physicalRates J) (criticalPoint φ s))
    (q0 : (parts J 0 0 (0,φ 0)).2 = 0) (m0 : deriv φ 0 = 0)
    (slope : ∀ s, |s| < δ → s ≠ 0 → 1 ≤ deriv φ s/s)
    (transverse : ∀ s, |s| < δ → InnerReference.transverse J φ s ≠ 0)
    (limit : ∀ l, Tendsto (fun s => collarGamma J φ (s,l)) (𝓝[≠] (0:ℝ))
      (𝓝 (continuedReference J φ 0 l))) :
    ContDiffAt ℝ 2 (fun p : Plane => continuedReference J φ p.1 p.2) (x,L) := by
  let q := fun s => (parts J 0 0 (s,φ s)).2
  let m := deriv φ
  let col := fun (v : Plane × Plane) s => (fderiv ℝ (physicalRates J) (criticalPoint φ s) v).1
  let a := col (0,(1,0))
  let b := col (0,(0,1))
  let c := col ((0,1),0)
  let Q := fun s => dslope q 0 s / dslope m 0 s
  let gamma := fun p : Plane => (Q p.1-a p.1-p.2*b p.1)/c p.1
  have coords (s) (hs : |s| < δ) : ContDiffAt ℝ ω (criticalPoint φ) s :=
    (contDiffAt_id.prodMk (curve s hs)).prodMk contDiffAt_const
  have qm (s) (hs : |s| < δ) : AnalyticAt ℝ q s ∧ AnalyticAt ℝ m s :=
    ⟨((field s hs).snd.comp (f := criticalPoint φ) s (coords s hs)).analyticAt,
      ((curve s hs).derivWithin (m := ω) (by simp)).analyticAt⟩
  have divided (s) (nz : s ≠ 0) :
      dslope q 0 s = q s/s ∧ dslope m 0 s = m s/s := by
    simp only [dslope_of_ne _ nz,slope_def_field,show q 0 = 0 from q0,show m 0 = 0 from m0,sub_zero,and_self]
  have colReg (v) (s) (hs : |s| < δ) : ContDiffAt ℝ 2 (col v) s :=
    (((field s hs).fderiv_right (m := 2) (by simp)).comp (f := criticalPoint φ) s
      ((coords s hs).of_le (by decide))).clm_apply contDiffAt_const |>.fst
  have cols (s) (hs : |s| < δ) :
      deriv (fun ε => (parts J ε 0 (s,φ s)).1) 0 = a s ∧
      deriv (fun l => (parts J 0 l (s,φ s)).1) 0 = b s ∧ InnerReference.transverse J φ s = c s := by
    let p : Plane := (s,φ s)
    have df := ((field s hs).differentiableAt (by decide)).hasFDerivAt
    have axis (v : Plane × Plane) (f : ℝ → Plane × Plane) (t : ℝ)
        (line : HasDerivAt f v t) (pt : f t = criticalPoint φ s) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (df.comp_hasDerivAt_of_eq t line pt.symm)
    exact ⟨(axis _ _ _ ((hasDerivAt_const 0 p).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0:ℝ)))) rfl).deriv,
      (axis _ _ _ ((hasDerivAt_const 0 p).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' 0))) rfl).deriv,
      (axis _ _ _ (((hasDerivAt_const (φ s) s).prodMk (hasDerivAt_id' (φ s))).prodMk (hasDerivAt_const _ (0:Plane))) rfl).deriv⟩
  have denom (s) (hs : |s| < δ) : 1 ≤ dslope m 0 s := by
    by_cases nz : s = 0
    · subst s
      apply ge_of_tendsto (x := 𝓝[≠] (0:ℝ))
        (((qm 0 hs).2.dslope 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have near : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ := continuous_abs.continuousAt.eventually_lt continuousAt_const hs
      filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t nt ht
      rw [(divided t nt).2]; exact slope t ht nt
    · rw [(divided s nz).2]; exact slope s hs nz
  have smooth (s l : ℝ) (hs : |s| < δ) : ContDiffAt ℝ 2 gamma (s,l) := by
    have quotient : ContDiffAt ℝ 2 Q s := ((qm s hs).1.dslope 0).contDiffAt.div
      ((qm s hs).2.dslope 0).contDiffAt (ne_of_gt (zero_lt_one.trans_le (denom s hs)))
    have cc : c s ≠ 0 := (cols s hs).2.2 ▸ transverse s hs
    have ar : ContDiffAt ℝ 2 a s := colReg (0,(1,0)) s hs
    have br : ContDiffAt ℝ 2 b s := colReg (0,(0,1)) s hs
    have cr : ContDiffAt ℝ 2 c s := colReg ((0,1),0) s hs
    have qa : ContDiffAt ℝ 2 (fun p : Plane => Q p.1-a p.1) (s,l) :=
      (quotient.sub ar).comp (f := (Prod.fst : Plane → ℝ)) (s,l) contDiffAt_fst
    have bl : ContDiffAt ℝ 2 (fun p : Plane => b p.1) (s,l) :=
      br.comp (f := (Prod.fst : Plane → ℝ)) (s,l) contDiffAt_fst
    have cl : ContDiffAt ℝ 2 (fun p : Plane => c p.1) (s,l) :=
      cr.comp (f := (Prod.fst : Plane → ℝ)) (s,l) contDiffAt_fst
    exact (qa.sub (contDiffAt_snd.mul bl)).div (g := fun p : Plane => c p.1) cl cc
  have punct (s l : ℝ) (hs : |s| < δ) (nz : s ≠ 0) : collarGamma J φ (s,l) = gamma (s,l) := by
    have speed : Q s = q s/m s := by
      dsimp only [Q]; rw [(divided s nz).1,(divided s nz).2,div_div_div_cancel_right₀ nz]
    obtain ⟨e,v,y⟩ := cols s hs
    change (q s/m s - _ - l*_) / InnerReference.transverse J φ s = (Q s-a s-l*b s)/c s
    rw [speed,e,v,y]
  have agree (s l : ℝ) (hs : |s| < δ) : continuedReference J φ s l = gamma (s,l) := by
    by_cases nz : s = 0
    · subst s
      have line := (smooth 0 l hs).continuousAt.comp (f := fun t : ℝ => (t,l)) (continuousAt_id.prodMk continuousAt_const)
      have near : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ := continuous_abs.continuousAt.eventually_lt continuousAt_const hs
      apply tendsto_nhds_unique (limit l)
      apply (line.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t nt ht using (punct t l ht nt).symm
    · exact (continuedReference_off_zero nz l).trans (punct s l hs nz)
  apply (smooth x L hx).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.abs.eventually_lt continuousAt_const hx] with p hp using agree p.1 p.2 hp

/-- Both orders of the genuine Fréchet Hessian of the inner excess. -/
structure CenteredMixedHessian (W : Plane → ℝ) (p : Plane) (bound : ℝ) : Prop where
  regular : ContDiffAt ℝ 2 W p
  mixed_bound : |secondVariation W p (1,0) (0,1)| ≤ bound
  symmetric : secondVariation W p (0,1) (1,0) = secondVariation W p (1,0) (0,1)

theorem centered_mixed_hessian {g : Plane → ℝ} {w : Wing} {r u L lo hi B : ℝ}
    (rp : 0 < r) (reg : ContDiffAt ℝ 2 g (u,L))
    (curve : ContDiffAt ℝ 2 φ (outward w*u))
    (ref : ContDiffAt ℝ 2 (fun p : Plane => continuedReference J φ p.1 p.2) (outward w*u,L))
    (width : lo < hi) (hl : L ∈ Icc lo hi)
    (read : MixedReading J φ w r (Icc lo hi) g u L B) :
    CenteredMixedHessian (fun p : Plane => innerExcess J φ w r g p.1 p.2) (u/r,L) (B*r) := by
  let b := (u/r,L)
  let W := fun p : Plane => innerExcess J φ w r g p.1 p.2
  let p := fun s : Plane => ((r*s.1,s.2):Plane)
  let x := fun s : Plane => outward w*(r*s.1)
  let q := fun s : Plane => (x s,s.2)
  have cancel : r*(u/r) = u := by field_simp
  have pb : p b = (u,L) := Prod.ext cancel rfl
  have xb : x b = outward w*u := congrArg (outward w*·) cancel
  have qb : q b = (outward w*u,L) := Prod.ext xb rfl
  have xp : ContDiffAt ℝ 2 x b := contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst)
  have smooth : ContDiffAt ℝ 2 W b :=
    ((((pb ▸ reg).comp (f := p) b ((contDiffAt_const.mul contDiffAt_fst).prodMk contDiffAt_snd)).sub
      ((xb ▸ curve).comp (f := x) b xp)).div_const (r^2)).sub
        ((qb ▸ ref).comp (f := q) b (xp.prodMk contDiffAt_snd))
  have same := (physical_mixed_derivative smooth width hl).unique read.centered
  refine ⟨smooth,same ▸ read.centered_bound,?_⟩
  change secondVariation W b (0,1) (1,0) = secondVariation W b (1,0) (0,1)
  simp only [SecondVariation.apply_eq]
  exact (smooth.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
