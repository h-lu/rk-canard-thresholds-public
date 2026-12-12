module
public import RKPilot.GeneralTableau.BridgeDetuningTarget

/-! First and second fixed-target variations of one genuine RK image. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
  {d r h : ℝ} {S : Plane → ℝ} {i : ℕ} {b : Plane}

def frame (w : Wing) (p : Plane) : Plane := (radius w p,p.2)

private theorem involution (w : Wing) (p : Plane) : frame w (frame w p) = p := by
  cases w <;> simp [frame,OverlapOrbit.radius,outward]

/-- Physical step in outward abscissa and physical ordinate, with L free. -/
def cell (T : Table n) (J : Data ρ) (w : Wing) (d ν h : ℝ) (p : Plane × ℝ) :=
  frame w (physicalStep T J w d ν h (frame w p.1,p.2))

theorem image_succ (i : ℕ) (b : Plane) :
    phaseImage T J φ w d r h S (i+1) b =
      cell T J w d (r^2) h (phaseImage T J φ w d r h S i b,b.2) := by
  change frame w (point T J φ w d r h S (i+1) b) = frame w (physicalStep _ _ _ _ _ _
    (frame w (frame w (point T J φ w d r h S i b)),b.2))
  rw [involution,point_succ]

theorem cell_smooth (reg : ContDiffAt ℝ ω (physicalStep T J w d (r^2) h)
    (point T J φ w d r h S i b,b.2)) :
    ContDiffAt ℝ 2 (cell T J w d (r^2) h) (phaseImage T J φ w d r h S i b,b.2) := by
  have fc : ContDiff ℝ 2 (frame w) := by unfold frame OverlapOrbit.radius; fun_prop
  let p := point T J φ w d r h S i b
  have sr : ContDiffAt ℝ 2 (physicalStep T J w d (r^2) h) (frame w (frame w p),b.2) := by
    rw [involution]; exact reg.of_le (by decide)
  exact fc.contDiffAt.comp (frame w p,b.2) (sr.comp (f := fun a : Plane × ℝ => (frame w a.1,a.2)) (frame w p,b.2)
    ((fc.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd))

/-- The input to an oriented physical step on a regraphed source. -/
def graphInput (g : Plane → ℝ) (p : Plane) : Plane × ℝ := ((p.1,g p),p.2)

/-- Both charts are evaluated on a neighbourhood of the same physical target. -/
theorem graph_step {q q' : Plane → Plane} {F : Plane × ℝ → Plane}
    (g : TargetChart q b) (k : TargetChart q' b)
    (step : ∀ z, q' z = F (q z,z.2)) :
    let out := fun p => F (graphInput g.height p)
    (fun p => k.height ((out p).1,p.2)) =ᶠ[𝓝 (target q b)] fun p => (out p).2 := by
  let lift := fun p : Plane => (g.phase p,p.2)
  have atB : lift (target q b) = b := Prod.ext g.atTarget rfl
  have toB := (g.smooth.continuousAt.prodMk continuousAt_snd).tendsto
  change Tendsto lift (𝓝 (target q b)) (𝓝 (lift (target q b))) at toB
  rw [atB] at toB
  filter_upwards [g.right,toB.eventually k.on_image] with p hx he
  have graph : q (lift p) = (p.1,g.height p) := Prod.ext hx rfl
  change k.height ((q' (lift p)).1,p.2) = (q' (lift p)).2 at he
  rw [step,graph] at he
  exact he

private theorem split_L (G : Plane →L[ℝ] ℝ) (v : ℝ) :
    G (v,1) = v*G (1,0)+G (0,1) := by
  rw [show ((v,1):Plane) = v • ((1,0):Plane)+(0,1) by ext <;> simp,map_add,map_smul,smul_eq_mul]

/-- At fixed output abscissa, the vertical and detuning stage columns both
lose the outgoing graph slope times their horizontal component. -/
theorem fixed_target_step {q q' : Plane → Plane} {F : Plane × ℝ → Plane}
    (g : TargetChart q b) (k : TargetChart q' b) (step : ∀ z, q' z = F (q z,z.2))
    (rg : ContDiffAt ℝ 2 q b) (rk : ContDiffAt ℝ 2 q' b) (rf : ContDiffAt ℝ 2 F (q b,b.2)) :
    let A := fderiv ℝ F (q b,b.2)
    let G := fderiv ℝ g.height (target q b)
    let K := fderiv ℝ k.height (target q' b)
    let v := A ((0,1),0)
    let l := A (0,1)
    K (0,1) = (v.2-K (1,0)*v.1)*G (0,1) + l.2-K (1,0)*l.1 := by
  let p := target q b
  let A := fderiv ℝ F (q b,b.2)
  let G := fderiv ℝ g.height p
  let K := fderiv ℝ k.height (target q' b)
  have input : graphInput g.height p = (q b,b.2) := by
    change (((q b).1,(q (g.phase (target q b),b.2)).2),b.2) = _
    rw [g.atTarget]
  let v := A ((0,1),0)
  let l := A (0,1)
  let m := G (0,1)
  have dir : A ((0,m),1) = m • v+l := by
    rw [show (((0,m),1):Plane × ℝ) = m • (((0,1),0):Plane × ℝ)+(0,1) by ext <;> simp,map_add,map_smul]
  let line := fun t : ℝ => (p.1,t)
  have dl : HasDerivAt line ((0,1):Plane) b.2 := (hasDerivAt_const b.2 p.1).prodMk (hasDerivAt_id' b.2)
  have dg := ((g.height_smooth rg).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b.2 dl
  have lift : HasDerivAt (fun t => graphInput g.height (line t)) (((0,m),1):Plane × ℝ) b.2 :=
    ((hasDerivAt_const b.2 p.1).prodMk dg).prodMk (hasDerivAt_id' b.2)
  have out := (rf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2 lift input.symm
  have outD : HasDerivAt (fun t => F (graphInput g.height (line t))) (m • v+l) b.2 := dir ▸ out
  have tar : ((F (graphInput g.height (line b.2))).1,b.2) = target q' b := by
    rw [show line b.2 = p from rfl,input,← step]; rfl
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b.2 outD
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b.2 outD
  have left : HasDerivAt (fun t => k.height ((F (graphInput g.height (line t))).1,t)) (K ((m • v+l).1,1)) b.2 := ((k.height_smooth rk).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2
    (dx.prodMk (hasDerivAt_id' b.2)) tar.symm
  have eq := dl.continuousAt.tendsto.eventually (graph_step g k step)
  have val : K ((m • v+l).1,1) = (m • v+l).2 := left.unique (dy.congr_of_eventuallyEq eq)
  rw [split_L] at val
  change (m*v.1+l.1)*K (1,0)+K (0,1) = m*v.2+l.2 at val
  dsimp only
  change K (0,1) = (v.2-K (1,0)*v.1)*m+l.2-K (1,0)*l.1
  linarith only [val]

/-- The fixed-target parameter column and the Hessian pulled back along
the horizontal graph map. Choosing the two preimages of target
directions gives the two inverse base factors in (S2.26). -/
def CellTransport {q q' : Plane → Plane} (F : Plane × ℝ → Plane)
    (g : TargetChart q b) (k : TargetChart q' b) : Prop :=
  let p := target q b
  let p' := target q' b
  let A := fderiv ℝ F (q b,b.2)
  let G := fderiv ℝ g.height p
  let K := fderiv ℝ k.height p'
  let v := A ((0,1),0)
  let l := A (0,1)
  let μ := v.2-K (1,0)*v.1
  let lift := fun u : Plane => ((u.1,G u),u.2)
  let baseColumn := fun u : Plane => ((A (lift u)).1,u.2)
  K (0,1) = μ*G (0,1)+l.2-K (1,0)*l.1 ∧
    ∀ u z, let s := secondVariation F (q b,b.2) (lift u) (lift z)
      secondVariation k.height p' (baseColumn u) (baseColumn z) =
        μ*secondVariation g.height p u z+s.2-K (1,0)*s.1

/-- In each Hessian direction the outgoing slope subtracts the horizontal
stage variation. The source Hessian carries the first-derivative multiplier. -/
theorem cell_transport {q q' : Plane → Plane} {F : Plane × ℝ → Plane}
    (g : TargetChart q b) (k : TargetChart q' b) (step : ∀ z, q' z = F (q z,z.2))
    (rg : ContDiffAt ℝ 2 q b) (rk : ContDiffAt ℝ 2 q' b) (rf : ContDiffAt ℝ 2 F (q b,b.2)) :
    CellTransport F g k := by
  refine ⟨fixed_target_step g k step rg rk rf,?_⟩
  intro u z
  let p := target q b
  let input := graphInput g.height
  let out := F ∘ input
  let A := fderiv ℝ F (q b,b.2)
  let G := fderiv ℝ g.height p
  let K := fderiv ℝ k.height (target q' b)
  let lift := fun u : Plane => ((u.1,G u),u.2)
  let v := A ((0,1),0)
  let V := secondVariation g.height p u z
  let s := secondVariation F (q b,b.2) (lift u) (lift z)
  have src : input p = (q b,b.2) := by
    change (((q b).1,(q (g.phase (target q b),b.2)).2),b.2) = _
    rw [g.atTarget]
  have dest : target out p = target q' b := by
    change ((F (input p)).1,b.2) = ((q' b).1,b.2)
    rw [src,← step]
  have gh := g.height_smooth rg
  have ir : ContDiffAt ℝ 2 input p := (contDiffAt_fst.prodMk gh).prodMk contDiffAt_snd
  have fr : ContDiffAt ℝ 2 F (input p) := src ▸ rf
  have outReg := fr.comp p ir
  have first := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    ((gh.differentiableAt (by decide)).hasFDerivAt)).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have col (a : Plane) : fderiv ℝ input p a = lift a :=
    congrArg (fun D : Plane →L[ℝ] Plane × ℝ => D a) first.fderiv
  have oc (a : Plane) : fderiv ℝ out p a = A (lift a) := by
    rw [show fderiv ℝ out p = _ from ((fr.differentiableAt (by decide)).hasFDerivAt.comp p
      (ir.differentiableAt (by decide)).hasFDerivAt).fderiv]
    change fderiv ℝ F (input p) (fderiv ℝ input p a) = _
    rw [src,col]
  have ihess : secondVariation input p u z = (((0,V),0):Plane × ℝ) :=
    (SecondVariation.prod (contDiffAt_fst.prodMk gh) (contDiffAt_snd (p := p)) u z).trans (Prod.ext
      ((SecondVariation.prod (contDiffAt_fst (p := p)) gh u z).trans
        (Prod.ext (SecondVariation.linear (.fst ℝ ℝ ℝ) p u z) rfl)) (SecondVariation.linear (.snd ℝ ℝ ℝ) p u z))
  have ohess : secondVariation out p u z = V • v+s := by
    rw [show secondVariation out p u z = _ from SecondVariation.comp fr ir u z,ihess,src,col,col]
    rw [show (((0,V),0):Plane × ℝ) = V • (((0,1),0):Plane × ℝ) by ext <;> simp,map_smul]
  have pull := hessian_of_graph outReg (dest ▸ k.height_smooth rk) (graph_step g k step) u z
  dsimp only at pull
  rw [dest,oc,oc,ohess] at pull
  change secondVariation k.height (target q' b) ((A (lift u)).1,u.2) ((A (lift z)).1,z.2) =
    (v.2-K (1,0)*v.1)*V+s.2-K (1,0)*s.1
  refine pull.trans ?_
  change V*v.2+s.2-K (1,0)*(V*v.1+s.1) = _
  ring

/-- The first and second recurrences on every retained physical edge,
including the edge that reaches or crosses the section. -/
theorem actual_fixed_target_step {U : Uniform} {e : Plane ≃ₜ Plane} {L ℓ C a t : ℝ} {N : ℕ}
    (stage : BranchRegular T J U w d (r^2) h L) (c : CollarChoice T J φ U w d r h ℓ S e)
    (curve : ContDiffAt ℝ 2 φ (outward w*t)) (arc : SectionArc T J φ U w d r h L C S a N)
    (hi : i ≤ N) (ht : t ∈ Icc (3*U.δ/4) a)
    (g : TargetChart (phaseImage T J φ w d r h S i) (t,L))
    (k : TargetChart (phaseImage T J φ w d r h S (i+1)) (t,L)) :
    CellTransport (cell T J w d (r^2) h) g k :=
  cell_transport g k (image_succ i) (image_regular stage c curve arc (by omega) ht)
    (image_regular stage c curve arc (by omega) ht) (cell_smooth (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
