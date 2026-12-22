module
public import RKPilot.GeneralTableau.DotMatchedShiftedReadback
import all RKPilot.GeneralTableau.OverlapOrbit

/-! The open physical launch law gives the seam for arbitrary continuation
lengths, also in an ambient neighbourhood of the closed detuning faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open BridgeDetuning ActualDetuningReadback AdmissionJets
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h C K σ B E Kₑ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
  {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}


variable {L : ℝ}

structure CoreStep (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r h : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  frozen : ∀ z, (e z).2 = z.2
  step : ∀ z ∈ collarCore U w,
    advance T J d (r^2) h z.2 w (collarGraphPoint φ (r^2) S z) = collarGraphPoint φ (r^2) S (e z)

theorem ShiftedGraph.core_step {A κ M C₀ ℓ Q Kχ : ℝ} {a1 : 1 ≤ A} {χ g S₀ : Plane → ℝ}
    {Ex : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    (sh : ShiftedGraph U Ex P g S₀ (r^2) h A κ C₀ ℓ Q M S e)
    (chart : coupledChart T J φ U w d (r^2) h A κ C₀ a1 χ Ex P D)
    (shift : CollarShift U w M h g) (cut : ChartCutoff U w χ Kχ)
    (valid : U.valid) (rp : 0 < r) : CoreStep T J φ U w d r h S e := by
  refine ⟨fun z => by rw [sh.step.inverse.forward,baseOnGraph,chart.fixed.cutoff],?_⟩
  intro z hz
  let p := chartOutput (oriented T w) J φ d (r^2) (w.sign*h) (S z) z
  have band := sh.fixed.1 z
  have taper : normalTaper A a1 (S z)=1 :=
    (normalTaper A a1).one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]; change |S z|≤A+1/4; linarith only [band])
  have one := cut.plateau z (core_inside_base valid w hz)
  have x : (e z).1=p.1 := by
    rw [sh.step.inverse.forward,baseOnGraph,chart.fixed.cutoff,taper,one,one_mul,one_mul]
    dsimp only [p]; ring
  have y : S (e z)=dividedHeight φ (r^2) p := by
    rw [sh.step.inverse.forward,sh.fixed.2.1,translatedHeight,shift.physical z hz,add_zero,
      (chart.normal_formula z).1 _ (by linarith only [band]),one]
    simp [p]
  exact Prod.ext x.symm (by
    change p.2 = φ (e z).1 + r^2*S (e z)
    rw [x,y,dividedHeight]
    field_simp [rp.ne']; ring)

theorem CoreStep.predecessor_inverse (c : CoreStep T J φ U w d r h S e) (b : Plane) :
    predecessor w e (inward w e b.2 b.1,b.2) = b.1 ∧ inward w e b.2 (predecessor w e b) = b.1 := by
  have fwd : base w b.2 (OverlapOrbit.radius w (e (base w b.2 b.1))) = e (base w b.2 b.1) :=
    rebase (w := w) (c.frozen (base w b.2 b.1))
  have back : (e.symm (base w b.2 b.1)).2 = b.2 := by
    simpa only [e.apply_symm_apply,base] using (c.frozen (e.symm (base w b.2 b.1))).symm
  constructor
  · change OverlapOrbit.radius w (e.symm (base w b.2 (OverlapOrbit.radius w (e (base w b.2 b.1))))) = b.1
    rw [fwd,e.symm_apply_apply,radius_base]
  · change OverlapOrbit.radius w (e (base w b.2 (OverlapOrbit.radius w (e.symm (base w b.2 b.1))))) = b.1
    rw [rebase back,e.apply_symm_apply,radius_base]

/-- Collar invariance holds on an open set of launches before iteration.
Transporting that equality identifies the two images on an entire germ. -/
theorem CoreStep.seam_germ {a : ℝ} (c : CoreStep T J φ U w d r h S e)

    (ha : base w L a ∈ collarCore U w) (i : ℕ) :
    ∀ᶠ b : Plane in 𝓝 (a,L), point T J φ w d r h S (i+1) b =
      point T J φ w d r h S i (inward w e b.2 b.1,b.2) := by
  have cont : Continuous (fun b : Plane => base w b.2 b.1) := by unfold base; fun_prop
  have openB : IsOpen (collarCore U w) := isOpen_ball.prod isOpen_ball
  filter_upwards [(cont.tendsto (a,L)).eventually (openB.mem_nhds ha)] with b hb
  let z := base w b.2 b.1
  let start := collarGraphPoint φ (r^2) S
  have step := c.step z hb
  have loc : base w b.2 (inward w e b.2 b.1) = e z := rebase (c.frozen z)
  change (advance T J d (r^2) h b.2 w)^[i+1] (start z) =
    (advance T J d (r^2) h b.2 w)^[i] (start (base w b.2 (inward w e b.2 b.1)))
  rw [Function.iterate_succ_apply,loc]
  exact congrArg ((advance T J d (r^2) h b.2 w)^[i]) step

theorem CoreStep.seam_target_jet {a lo : ℝ} (c : CoreStep T J φ U w d r h S e)
    (ha : base w L a ∈ collarCore U w)
    (endpoint : inward w e L a = lo) (i : ℕ)
    (g : TargetChart (phaseImage T J φ w d r h S i) (lo,L))
    (k : TargetChart (phaseImage T J φ w d r h S (i+1)) (a,L)) : TargetSeam g k := by
  let q := phaseImage T J φ w d r h S
  let p := target (q (i+1)) (a,L)
  let lift := fun z : Plane => (k.phase z,z.2)
  let inner := fun b : Plane => (inward w e b.2 b.1,b.2)
  have atOuter : lift p = (a,L) := Prod.ext k.atTarget rfl
  have atInner : inner (a,L) = (lo,L) := Prod.ext endpoint rfl
  have toOuter : Tendsto lift (𝓝 p) (𝓝 (a,L)) := atOuter ▸ (k.smooth.continuousAt.prodMk continuousAt_snd).tendsto
  have cont : Continuous inner := by
    dsimp only [inner,inward,OverlapOrbit.radius,base]
    fun_prop
  have toInner : Tendsto (inner ∘ lift) (𝓝 p) (𝓝 (lo,L)) := atInner ▸ (cont.tendsto (a,L)).comp toOuter
  have seam : ∀ᶠ b in 𝓝 (a,L), q (i+1) b = q i (inner b) := by
    filter_upwards [c.seam_germ ha i] with b hb
    exact congrArg (fun v : Plane => (OverlapOrbit.radius w v,v.2)) hb
  have shared : p = target (q i) (lo,L) := by
    have coord : (q (i+1) (a,L)).1 = (q i (lo,L)).1 := congrArg Prod.fst (seam.self_of_nhds.trans (congrArg (q i) atInner))
    exact Prod.ext coord rfl
  have same : k.height =ᶠ[𝓝 p] g.height := by
    filter_upwards [toOuter.eventually seam,k.right,toInner.eventually g.on_image] with z step hx equal
    change g.height (target (q i) (inner (lift z))) = (q i (inner (lift z))).2 at equal
    have hits : target (q i) (inner (lift z)) = z := Prod.ext ((congrArg Prod.fst step).symm.trans hx) rfl
    rw [hits,← step] at equal
    exact equal.symm
  exact ⟨shared,same,same.fderiv_eq.trans (congrArg (fderiv ℝ g.height) shared),
    fun v u => (SecondVariation.congr same v u).trans (congrArg (fun z => secondVariation g.height z v u) shared)⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
