module
public import RKPilot.GeneralTableau.BridgeDetuningStages

/-! Inversion and differentiation of a transported arc at fixed outward abscissa. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

/-- Change from launch phase and detuning to target abscissa and detuning. -/
def target (q : Plane → Plane) (b : Plane) : Plane := ((q b).1,b.2)

structure TargetChart (q : Plane → Plane) (b : Plane) where
  phase : Plane → ℝ
  atTarget : phase (target q b) = b.1
  smooth : ContDiffAt ℝ 2 phase (target q b)
  right : ∀ᶠ p in 𝓝 (target q b), (q (phase p,p.2)).1 = p.1
  left : ∀ᶠ z in 𝓝 b, phase (target q z) = z.1

variable {q : Plane → Plane} {b : Plane}

/-- The inverse phase is constructed on an open neighbourhood even when the
retained target is an endpoint of a closed image. -/
theorem target_chart (reg : ContDiffAt ℝ 2 q b)
    (pos : 0 < (fderiv ℝ q b (1,0)).1) : Nonempty (TargetChart q b) := by
  let c := target q b
  let f := fun u : Plane × ℝ => (q (u.2,u.1.2)).1-u.1.1
  have smooth : ContDiffAt ℝ 2 f (c,b.1) :=
    (reg.fst.comp (f := fun u : Plane × ℝ => (u.2,u.1.2)) (c,b.1) (by fun_prop)).sub
      (contDiffAt_fst.comp _ contDiffAt_fst)
  have axis := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b.1
    ((hasDerivAt_const b.1 c).prodMk (hasDerivAt_id' b.1))
  have x := reg.differentiableAt (by decide)
  have col := x.hasFDerivAt.fst.comp_hasDerivAt b.1
    ((hasDerivAt_id' b.1).prodMk (hasDerivAt_const b.1 b.2))
  have eq : fderiv ℝ f (c,b.1) (0,1) = (fderiv ℝ q b (1,0)).1 := axis.unique (col.sub_const c.1)
  have inv : ((fderiv ℝ f (c,b.1)).comp (.inr ℝ Plane ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ pos.ne'),ContinuousLinearMap.ext_ring ?_⟩
    simpa using eq.symm
  let pre := smooth.implicitFunction (by decide) inv
  refine ⟨⟨pre,smooth.implicitFunction_apply_self (by decide) inv,
    smooth.contDiffAt_implicitFunction (by decide) inv,?_,?_⟩⟩
  · filter_upwards [smooth.eventually_apply_implicitFunction (by decide) inv] with p hp
    exact sub_eq_zero.mp (hp.trans (sub_self _))
  · have back : ContinuousAt (fun u : Plane => (target q u,u.1)) b :=
      (reg.continuousAt.fst.prodMk continuousAt_snd).prodMk continuousAt_fst
    filter_upwards [back.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by decide) inv)]
      with z hz
    exact hz.mp (by simp [f,c,target])

def TargetChart.height (g : TargetChart q b) (p : Plane) := (q (g.phase p,p.2)).2

theorem TargetChart.height_smooth (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b) :
    ContDiffAt ℝ 2 g.height (target q b) := by
  have eq : (g.phase (target q b),(target q b).2) = b := Prod.ext g.atTarget rfl
  exact (eq ▸ reg.snd).comp (f := fun p : Plane => (g.phase p,p.2)) (target q b)
    (g.smooth.prodMk contDiffAt_snd)

theorem TargetChart.on_image (g : TargetChart q b) :
    (fun u => g.height (target q u)) =ᶠ[𝓝 b] fun u => (q u).2 := by
  filter_upwards [g.left] with u hu
  change (q (g.phase (target q u),u.2)).2 = _
  rw [hu]

private theorem split_column {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Plane →L[ℝ] F) (v : Plane) :
    A v = v.1 • A (1,0) + v.2 • A (0,1) := by
  have eq : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [eq,map_add,map_smul,map_smul]

/-- The launch column and the fixed-target column at the same physical
point. The second identity eliminates the motion of the inverse phase. -/
theorem TargetChart.columns (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b)
    (pos : 0 < (fderiv ℝ q b (1,0)).1) :
    let A := fderiv ℝ q b
    let H := fderiv ℝ g.height (target q b)
    H (1,0) = (A (1,0)).2/(A (1,0)).1 ∧ H (0,1) = (A (0,1)).2-H (1,0)*(A (0,1)).1 := by
  let A := fderiv ℝ q b
  let H := fderiv ℝ g.height (target q b)
  have d := (reg.differentiableAt (by decide)).hasFDerivAt
  have dg := d.fst.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have ht := ((g.height_smooth reg).differentiableAt (by decide)).hasFDerivAt.comp b dg
  have rule := d.snd.unique (ht.congr_of_eventuallyEq g.on_image.symm)
  have atDir (v : Plane) : (A v).2 = (A v).1 * H (1,0) + v.2 * H (0,1) := by
    exact (congrArg (fun f : Plane →L[ℝ] ℝ => f v) rule).trans (split_column H ((A v).1,v.2))
  have x := atDir (1,0)
  have l := atDir (0,1)
  dsimp only [Prod.fst,Prod.snd,zero_mul,add_zero,one_mul] at x l
  exact ⟨(eq_div_iff pos.ne').mpr (by linarith only [x]),by linarith only [l]⟩

/-- Twice differentiating the graph identity as a germ removes the second
variation of the horizontal output from the vertical one. -/
theorem hessian_of_graph {height : Plane → ℝ} (reg : ContDiffAt ℝ 2 q b)
    (smooth : ContDiffAt ℝ 2 height (target q b))
    (graph : (fun z => height (target q z)) =ᶠ[𝓝 b] fun z => (q z).2) (v u : Plane) :
    let A := fderiv ℝ q b
    let p := target q b
    let s := secondVariation q b v u
    secondVariation height p ((A v).1,v.2) ((A u).1,u.2) =
      s.2-fderiv ℝ height p (1,0)*s.1 := by
  have tr : ContDiffAt ℝ 2 (target q) b := reg.fst.prodMk contDiffAt_snd
  have first := (reg.differentiableAt (by decide)).hasFDerivAt
  have base := first.fst.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have two := SecondVariation.comp smooth tr v u
  have on := SecondVariation.congr graph v u
  rw [show secondVariation (fun p => (q p).2) b v u = _ from
    SecondVariation.linear_comp (.snd ℝ ℝ ℝ) reg v u] at on
  have lift : secondVariation (target q) b v u = ((secondVariation q b v u).1,0) := by
    exact (SecondVariation.prod reg.fst (contDiffAt_snd (p := b)) v u).trans (Prod.ext
      (SecondVariation.linear_comp (.fst ℝ ℝ ℝ) reg v u) (SecondVariation.linear (.snd ℝ ℝ ℝ) b v u))
  rw [lift,split_column (fderiv ℝ height _) (_,0)] at two
  have fd : fderiv ℝ (target q) b = _ := base.fderiv
  rw [fd] at two
  change _ = (secondVariation q b v u).2 at on
  dsimp only at two ⊢
  change _ = (secondVariation q b v u).1 * _ + 0 * _ +
    secondVariation height (target q b) (((fderiv ℝ q b) v).1,v.2) (((fderiv ℝ q b) u).1,u.2) at two
  linarith only [two,on]

/-- The full fixed-target Hessian pulled back to two launch directions.
The target slope multiplies the second variation of the projected base. -/
theorem TargetChart.hessian (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b) (v u : Plane) :
    let A := fderiv ℝ q b
    let p := target q b
    let s := secondVariation q b v u
    secondVariation g.height p ((A v).1,v.2) ((A u).1,u.2) =
      s.2-fderiv ℝ g.height p (1,0)*s.1 :=
  hessian_of_graph reg (g.height_smooth reg) g.on_image v u

variable {n N : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {U : Uniform} {w : Wing} {d r h L ℓ C a t : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

theorem projection_positive (arc : SectionArc T J φ U w d r h L C S a N)
    {i : ℕ} (hi : i ≤ N+1) (ht : t ∈ Icc (3*U.δ/4) a)
    (reg : ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L)) :
    0 < (fderiv ℝ (phaseImage T J φ w d r h S i) (t,L) (1,0)).1 := by
  let x := fun j s => (arcCoordinates T J φ w d r h L S j s).1
  have col := (reg.differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L))
  change HasDerivAt (x i) ((fderiv ℝ (phaseImage T J φ w d r h S i) (t,L) (1,0)).1) t at col
  rw [← col.deriv]
  by_cases before : i ≤ N
  · exact (arc.distortion i before t ht).1
  · have eq : i = N+1 := by omega
    obtain ⟨pos,_,range⟩ := arc.distortion N le_rfl t ht
    have lo : (1/2:ℝ) ≤ deriv (x (N+1)) t/deriv (x N) t := range.1
    rw [eq]
    change 0 < deriv (x N) t at pos
    linarith only [(le_div_iff₀ pos).mp lo,pos]

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
