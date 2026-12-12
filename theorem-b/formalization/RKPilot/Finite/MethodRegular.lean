module
public import RKPilot.Finite.FlowRegular
public import RKPilot.Finite.PlaneLocal

/-! The displacement and its physical step derivative vary jointly through all nearby order-two tableaux. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open scoped Matrix.Norms.Elementwise
variable {T : Method} {q d t y k : ℝ}

theorem unique_step (hk : k ∈ stepRange) : UniqueDiffWithinAt ℝ stepRange k :=
  uniqueDiffOn_Ioc _ _ _ hk

theorem unique_chain (hd : d ∈ dRange) : UniqueDiffWithinAt ℝ dRange d :=
  uniqueDiffOn_Icc (by norm_num : (1:ℝ)/2 < 3/2) _ hd

theorem unique_gain (hq : q ∈ qRange) : UniqueDiffWithinAt ℝ qRange q :=
  uniqueDiffOn_Icc (by norm_num : (3:ℝ)/4 < 1+1/75000) _ hq

theorem unique_y (hy : y ∈ yRange) : UniqueDiffWithinAt ℝ yRange y :=
  uniqueDiffOn_Icc (by norm_num [yMin,yMax] : yMin < yMax) _ hy

def valueSlope (T : Method) (y k : ℝ) : Plane := (displacement T y k,stepSlope T y k)
def jet (f : TestPoint → ℝ) (x : TestPoint) : Plane := (f x, fderiv ℝ f x (0,0,1))

theorem jet_smooth {f : TestPoint → ℝ} {x : TestPoint} (c : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (jet f) x :=
  (c.of_le (by decide)).prodMk ((c.fderiv_right (by decide)).clm_apply contDiffAt_const)

theorem step_law {f : TestPoint → ℝ} (M : Model T y k)
    (c : ContDiffAt ℝ 2 f (position T y k))
    (e : ∀ᶠ x in 𝓝 (position T y k), valid x → f x = physicalValue x) :
    HasDerivWithinAt (displacement T y) (jet f (position T y k)).2 stepRange k := by
  have s : HasDerivAt (position T y) (0,0,1) k :=
    (hasDerivAt_const k T).prodMk ((hasDerivAt_const k y).prodMk (hasDerivAt_id' k))
  have v := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt k s
  apply v.hasDerivWithinAt.congr_of_eventuallyEq _ (e.self_of_nhds M).symm
  filter_upwards [(s.continuousAt.eventually e).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hk
  exact (ht ⟨M.tables,M.arg,hk⟩).symm

theorem Model.slope (M : Model T y k) :
    HasDerivWithinAt (displacement T y) (stepSlope T y k) stepRange k := by
  obtain ⟨f,c,e⟩ := M.displacement_germ
  have a := step_law M c e
  unfold stepSlope
  rwa [a.derivWithin (unique_step M.step)]

theorem Model.stationary_iff (M : Model T y k) :
    stationary T y k ↔ valueSlope T y k = 0 := by
  constructor
  · intro h
    exact Prod.ext h.2.1 (h.2.2.derivWithin (unique_step M.step))
  intro h
  have a : stepSlope T y k = 0 := congrArg Prod.snd h
  exact ⟨M.step,congrArg Prod.fst h,a ▸ M.slope⟩

theorem Model.jet_germ (M : Model T y k) :
    ∃ f : TestPoint → Plane, ContDiffAt ℝ 1 f (position T y k) ∧
      ∀ᶠ x in 𝓝 (position T y k), valid x → f x = valueSlope x.1 x.2.1 x.2.2 := by
  obtain ⟨f,c,e⟩ := M.displacement_germ
  refine ⟨jet f,jet_smooth c,?_⟩
  filter_upwards [c.eventually (by decide),eventually_eventually_nhds.mpr e] with x cx ex
  intro N
  exact Prod.ext (ex.self_of_nhds N) ((step_law N cx ex).derivWithin (unique_step N.step)).symm

theorem Model.around (M : Model T y k) :
    ∀ᶠ A in 𝓝 T, SmallStep.orderTwo A → Model A y k := by
  filter_upwards [RK.nearby_eventually (M.tables .attracting).near,
    RK.nearby_eventually (M.tables .repelling).near] with A ha hr
  intro o
  exact ⟨fun w => ⟨by cases w <;> assumption,o⟩,M.arg,M.step⟩

theorem Model.method_germ (M : Model T y k) :
    ∃ H : Method → Plane, ContDiffAt ℝ 1 H T ∧
      ∀ᶠ A in 𝓝 T, SmallStep.orderTwo A → Model A y k ∧ H A = valueSlope A y k := by
  obtain ⟨f,c,e⟩ := M.jet_germ
  let i := fun A => position A y k
  have h : ContDiff ℝ 1 i := by unfold i position; fun_prop
  refine ⟨f ∘ i,c.comp T h.contDiffAt,?_⟩
  filter_upwards [M.around,h.continuous.continuousAt.eventually e] with A a b
  exact fun o => ⟨a o,b (a o)⟩

end
end RKPilot.Physical.Finite
