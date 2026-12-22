module
public import RKPilot.GeneralTableau.BridgeDetuningForcing
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.NormalConsistency

/-! The detuning coefficient of (S2.4) through the removable point. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical
open scoped Topology ContDiff
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ}

/-- The quotient q/φ' cancels from the detuning column, including at x=0. -/
theorem referenceSlope_eq (J : Data ρ) (φ : ℝ → ℝ) (x : ℝ) :
    referenceSlope J φ x = -deriv (fun l => (parts J 0 l (x,φ x)).1) 0 /
      InnerReference.transverse J φ x := by
  unfold referenceSlope collarGamma InnerReference.transverse
  dsimp only
  ring

theorem referenceSlope_zero {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    (h0 : (0 : C4) ∈ disc ρ) (origin : φ 0 = 0) : referenceSlope J φ 0 = 0 := by
  let e : C4 := ![0,0,0,1]
  have ray : HasDerivAt (fun t : ℂ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const e
  have row : DifferentiableAt ℂ (fun v => (rates J v).1) 0 :=
    (rates_analytic hn hj h0).differentiableAt.fst
  have d := row.hasFDerivAt.comp_hasDerivAt_of_eq 0 ray (by simp)
  rw [transverse_zero hn hj h0 e (by rfl)] at d
  have axis := d.real_of_complex
  rw [referenceSlope_eq, origin]
  have eq : (fun l : ℝ => (parts J 0 l (0,0)).1) =
      fun l : ℝ => ((rates J ((l : ℂ) • e)).1).re := by
    funext l
    rw [rates_real]
    have coord : coords (0,0) 0 l = (l : ℂ) • e := by ext i; fin_cases i <;> simp [coords,e]
    simp [coord]
  have db : deriv (fun l : ℝ => ((rates J ((l : ℂ) • e)).1).re) 0 = 0 := axis.deriv
  rw [eq,db,neg_zero,zero_div]

private theorem slope_continuous {x : ℝ} (curve : ContinuousAt φ x)
    (reg : ContDiffAt ℝ 2 (physicalRates J) (criticalPoint φ x))
    (c : InnerReference.transverse J φ x ≠ 0) : ContinuousAt (referenceSlope J φ) x := by
  let D := fun x => fderiv ℝ (physicalRates J) (criticalPoint φ x)
  have pointCont : ContinuousAt (criticalPoint φ) x :=
    (continuousAt_id.prodMk curve).prodMk continuousAt_const
  have dc : ContinuousAt D x := (reg.fderiv_right (m := 1) (by norm_num)).continuousAt.comp pointCont
  have cols : ∀ᶠ y in 𝓝 x, let A := D y
      deriv (fun l => (parts J 0 l (y,φ y)).1) 0 = (A (0,(0,1))).1 ∧
      InnerReference.transverse J φ y = (A ((0,1),0)).1 := by
    filter_upwards [pointCont.tendsto.eventually (reg.eventually (by decide))] with y hy
    let p : Plane := (y,φ y)
    have lineL : HasDerivAt (fun l : ℝ => (p,((0,l):Plane))) ((0,(0,1)) : Plane × Plane) 0 :=
      (hasDerivAt_const (0:ℝ) p).prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ)))
    have lineY : HasDerivAt (fun v : ℝ => (((y,v):Plane),(0:Plane))) (((0,1),0) : Plane × Plane) (φ y) :=
      ((hasDerivAt_const (φ y) y).prodMk (hasDerivAt_id' (φ y))).prodMk (hasDerivAt_const (φ y) (0:Plane))
    have dyReg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ y) := hy.differentiableAt (by decide)
    have l := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (dyReg.hasFDerivAt.comp_hasDerivAt (0:ℝ) lineL)
    have v := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ y)
      (dyReg.hasFDerivAt.comp_hasDerivAt (φ y) lineY)
    exact ⟨l.deriv,v.deriv⟩
  let f := fun y => -((D y) (0,(0,1))).1 / ((D y) ((0,1),0)).1
  have cont : ContinuousAt f x :=
    (dc.clm_apply (continuousAt_const (y := ((0,(0,1)) : Plane × Plane)))).fst.neg.div
      (dc.clm_apply (continuousAt_const (y := (((0,1),0) : Plane × Plane)))).fst
      (cols.self_of_nhds.2 ▸ c)
  apply cont.congr_of_eventuallyEq
  filter_upwards [cols] with y hy
  rw [referenceSlope_eq,hy.1,hy.2]

/-- Transfer the two punctured reference secants at L=0,1 to the true
parameter coefficient. Continuity supplies the endpoint of a last cell. -/
theorem referenceSlope_change {δ M : ℝ} (ref : InnerReference.Bounds J φ δ M) (dp : 0 < δ)
    (curve : ContinuousAt φ 0) (smooth : ContDiffAt ℝ 2 (physicalRates J) (criticalPoint φ 0))
    {x y : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) (nx : x ≠ 0) :
    |referenceSlope J φ x-referenceSlope J φ y| ≤ 3*M*|x-y| := by
  have punct (v : ℝ) (hv : |v| ≤ δ) (nv : v ≠ 0) :
      |referenceSlope J φ x-referenceSlope J φ v| ≤ 3*M*|x-v| := by
    have b := ref.change v x 0 hv hx nv nx
    have a := ref.change v x 1 hv hx nv nx
    have form : referenceSlope J φ x-referenceSlope J φ v =
        (collarGamma J φ (x,1)-collarGamma J φ (v,1))-
        (collarGamma J φ (x,0)-collarGamma J φ (v,0)) := by unfold referenceSlope; ring
    rw [form]
    exact (abs_sub ..).trans (by norm_num at a b; linarith only [a,b])
  by_cases ny : y = 0
  · subst y
    have nonzero : InnerReference.transverse J φ 0 ≠ 0 := by
      have upper := (ref.vertical 0 (by simpa using dp.le)).2
      linarith
    have cont := slope_continuous curve smooth nonzero
    have left : ContinuousAt (fun v => |referenceSlope J φ x-referenceSlope J φ v|) 0 :=
      (continuousAt_const.sub cont).abs
    have right : ContinuousAt (fun v : ℝ => 3*M*|x-v|) 0 := by fun_prop
    apply le_of_tendsto_of_tendsto (b := 𝓝[≠] (0:ℝ))
      (left.tendsto.mono_left nhdsWithin_le_nhds) (right.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, ((continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using dp : |(0:ℝ)| < δ)).filter_mono nhdsWithin_le_nhds)] with v nv hv
    exact punct v hv.le nv
  · exact punct y hy ny

/-- Continue the L-independent coefficient from the punctured bridge. Its
limit is taken in the physical coordinate, before passing to inner variables. -/
def continuedReference (J : Data ρ) (φ : ℝ → ℝ) (x L : ℝ) : ℝ :=
  (if x = 0 then limUnder (𝓝[≠] (0:ℝ)) (fun u => collarGamma J φ (u,0))
   else collarGamma J φ (x,0)) + L*referenceSlope J φ x

theorem continuedReference_off_zero {x : ℝ} (hx : x ≠ 0) (L : ℝ) :
    continuedReference J φ x L = collarGamma J φ (x,L) := by
  simp only [continuedReference,hx,↓reduceIte,reference_affine J φ x L]

/-- The value used at the section is the limit of the paper reference for
each L. The same spatially Lipschitz intercept works across both wings. -/
theorem continuedReference_limit {δ M : ℝ} (ref : InnerReference.Bounds J φ δ M) (dp : 0 < δ)
    (mp : 0 ≤ M) (curve : ContinuousAt φ 0) (smooth : ContDiffAt ℝ 2 (physicalRates J) (criticalPoint φ 0))
    (L : ℝ) : Tendsto (fun x => collarGamma J φ (x,L)) (𝓝[≠] (0:ℝ))
      (𝓝 (continuedReference J φ 0 L)) := by
  let f := fun x => collarGamma J φ (x,0)
  let s := {x : ℝ | |x| ≤ δ ∧ x ≠ 0}
  have lip : LipschitzOnWith ⟨M,mp⟩ f s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |f x-f y| ≤ M*|x-y|
    simpa only [f,Real.dist_eq,abs_zero,add_zero,mul_one] using ref.change y x 0 hy.1 hx.1 hy.2 hx.2
  obtain ⟨g,lg,eq⟩ := lip.extend_real
  have near : f =ᶠ[𝓝[≠] (0:ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin,((continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using dp : |(0:ℝ)| < δ)).filter_mono nhdsWithin_le_nhds)] with x nx hx
    exact eq ⟨hx.le,nx⟩
  have tf : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (g 0)) :=
    (lg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' near.symm
  have nonzero : InnerReference.transverse J φ 0 ≠ 0 := by
    have upper := (ref.vertical 0 (by simpa using dp.le)).2
    linarith
  have ts : Tendsto (referenceSlope J φ) (𝓝[≠] 0) (𝓝 (referenceSlope J φ 0)) :=
    (slope_continuous curve smooth nonzero).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto _ _ (𝓝 ((if (0:ℝ) = 0 then limUnder (𝓝[≠] (0:ℝ)) f else f 0)+L*referenceSlope J φ 0))
  simp only [↓reduceIte,tf.limUnder_eq]
  exact (tf.add (tendsto_const_nhds.mul ts)).congr' (Eventually.of_forall fun x => (reference_affine J φ x L).symm)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
