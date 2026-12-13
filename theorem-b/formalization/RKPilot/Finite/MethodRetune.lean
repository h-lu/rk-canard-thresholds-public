module
public import RKPilot.Finite.MethodRegular

/-! Transverse control equations in any admissible chart of order-two methods. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open scoped Matrix.Norms.Elementwise
variable {T : Method} {q d t y k : ℝ}

def controls (t : ℝ) (p : Plane) := lift p.2 p.1 t
def readings (t y k : ℝ) (p : Plane) := valueSlope (controls t p) y k

theorem controls_smooth (t : ℝ) : ContDiff ℝ 2 (controls t) :=
  lifted_smooth.comp (by fun_prop : ContDiff ℝ 2 (fun p : Plane => ((p.2,p.1),t)))

theorem readings_smooth (M : Model (lift q d t) y k) :
    ContDiffAt ℝ 1 (readings t y k) (d,q) := by
  obtain ⟨H,c,e⟩ := M.method_germ
  have a := (controls_smooth t).contDiffAt (x := (d,q))
  refine (c.comp (d,q) (a.of_le (by decide))).congr_of_eventuallyEq ?_
  filter_upwards [a.continuousAt.eventually e] with p hp
  exact (hp (lift_orderTwo ..)).2.symm

theorem first_deriv {f : ℝ → Plane} {v : Plane} {u : ℝ} (h : HasDerivAt f v u) :
    HasDerivAt (fun x => (f x).1) v.1 u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h

theorem second_deriv {f : ℝ → Plane} {v : Plane} {u : ℝ} (h : HasDerivAt f v u) :
    HasDerivAt (fun x => (f x).2) v.2 u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h

theorem signed.controls_det (hq : q ∈ qRange) (hd : d ∈ dRange) (s : signed q d t y k)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    {F : P × Plane → Plane} (c : ContDiffAt ℝ 1 F (x,d,q))
    (e : ∀ᶠ p in 𝓝 (d,q), F (x,p) = readings t y k p) :
    Planar.det (fderiv ℝ F (x,d,q) (0,1,0)) (fderiv ℝ F (x,d,q) (0,0,1)) ≠ 0 := by
  let L := fderiv ℝ F (x,d,q)
  have h := (c.differentiableAt (by decide)).hasFDerivAt
  have a : HasDerivAt (fun u => readings t y k (u,q)) (L (0,1,0)) d := by
    have v := (hasDerivAt_id' d).prodMk (hasDerivAt_const d q)
    exact (h.comp_hasDerivAt d ((hasDerivAt_const d x).prodMk v)).congr_of_eventuallyEq
      ((v.continuousAt.eventually e).mono fun _ h => h.symm)
  have b : HasDerivAt (fun u => readings t y k (d,u)) (L (0,0,1)) q := by
    have v := (hasDerivAt_const q d).prodMk (hasDerivAt_id' q)
    exact (h.comp_hasDerivAt q ((hasDerivAt_const q x).prodMk v)).congr_of_eventuallyEq
      ((v.continuousAt.eventually e).mono fun _ h => h.symm)
  change (L (0,1,0)).1 * (L (0,0,1)).2 - (L (0,0,1)).1 * (L (0,1,0)).2 ≠ 0
  rw [← (first_deriv a).hasDerivWithinAt.derivWithin (unique_chain hd),
    ← (second_deriv b).hasDerivWithinAt.derivWithin (unique_gain hq),
    ← (first_deriv b).hasDerivWithinAt.derivWithin (unique_gain hq),
    ← (second_deriv a).hasDerivWithinAt.derivWithin (unique_chain hd)]
  exact s.2.2.2

theorem retune_of_signed (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (hy : y ∈ yRange) (s : signed q d t y k) : retunes q d t y k := by
  have M := Model.lifted hq hd ht hy s.1.1
  obtain ⟨H,c,e⟩ := M.method_germ
  intro n chart smooth order center
  let x : (Fin n → ℝ) × Plane := (0,d,q)
  let F := H ∘ chart
  have b : chart x = lift q d t := center.self_of_nhds
  have cf : ContDiffAt ℝ 1 F x := by
    rw [← b] at c
    exact c.comp _ (smooth.of_le (by decide))
  have law : ∀ᶠ v in 𝓝 x, Model (chart v) y k ∧ F v = valueSlope (chart v) y k := by
    rw [← b] at e
    filter_upwards [smooth.continuousAt.eventually e,order] with v hv ov
    exact hv ov
  have eq : F x = 0 := law.self_of_nhds.2.trans (by rw [b]; exact M.stationary_iff.mp s.1)
  have ctr : ∀ᶠ p in 𝓝 (d,q), F (0,p) = readings t y k p := by
    have a : Continuous (fun p : Plane => ((0 : Fin n → ℝ),p)) := by fun_prop
    filter_upwards [center,a.continuousAt.eventually law] with p hp l
    rw [l.2,hp]; rfl
  obtain ⟨adjust,ad,smooth',hz,_⟩ := Planar.local_zero cf eq (signed.controls_det hq hd s cf ctr)
  have f : ContinuousAt (fun u => (u,adjust u)) 0 := continuousAt_id.prodMk smooth'.continuousAt
  change ∀ᶠ v in 𝓝 (0,d,q), _ at law
  rw [← ad] at law
  refine ⟨adjust,ad,smooth'.continuousAt,?_⟩
  filter_upwards [hz,f.eventually law] with u hu l
  exact ⟨l.1.root,l.1.stationary_iff.mpr (l.2.symm.trans hu)⟩

/-- Realize either nonzero step derivative near the same marked equality by
solving directly for zero displacement and a prescribed small slope. -/
theorem orientations_of_signed (hq : q ∈ interior qRange) (hd : d ∈ interior dRange)
    (ht : t ∈ tRange) (hy : y ∈ yRange) (s : signed q d t y k) :
    bothOrientations q d t y k := by
  have M := Model.lifted (interior_subset hq) (interior_subset hd) ht hy s.1.1
  have zero : readings t y k (d,q) = 0 := M.stationary_iff.mp s.1
  intro ε he σ hs
  let F := fun x : ℝ × Plane => readings t y k x.2 - (0,σ*x.1)
  let a : ℝ × Plane := (0,d,q)
  have c : ContDiffAt ℝ 1 F a :=
    ((readings_smooth M).comp a contDiffAt_snd).sub (by fun_prop)
  have z : F a = 0 := by simp [F,a,zero,show ((0,0) : Plane) = 0 from rfl]
  have eq : ∀ᶠ p in 𝓝 (d,q), F (0,p) = readings t y k p :=
    Eventually.of_forall fun p => by simp [F,show ((0,0) : Plane) = 0 from rfl]
  obtain ⟨g,b,r,e,_⟩ := Planar.local_zero c z
    (signed.controls_det (interior_subset hq) (interior_subset hd) s c eq)
  have bound : ∀ᶠ p : Plane in 𝓝 (d,q),
      p.1 ∈ dRange ∧ p.2 ∈ qRange ∧ |p.1-d| < ε ∧ |p.2-q| < ε := by
    have h₁ : Continuous (fun p : Plane => |p.1-d|) := by fun_prop
    have h₂ : Continuous (fun p : Plane => |p.2-q|) := by fun_prop
    exact (continuous_fst.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hd)).and
      ((continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hq)).and
        ((h₁.continuousAt.eventually_lt continuousAt_const (by simpa using he)).and
          (h₂.continuousAt.eventually_lt continuousAt_const (by simpa using he))))
  rw [← b] at bound
  obtain ⟨v,⟨⟨h,h₁,h₂,h₃⟩,hv⟩,pos⟩ :=
    (((r.continuousAt.eventually bound).and e).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  have law : readings t y k (g v) = (0,σ*v) := sub_eq_zero.mp hv
  have sl : stepSlope (lift (g v).2 (g v).1 t) y k = σ*v := congrArg Prod.snd law
  refine ⟨_,h,_,h₁,h₂,h₃,congrArg Prod.fst law,?_⟩
  rw [sl,← mul_assoc]
  have sq : σ*σ = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl <;> norm_num
  rw [sq,one_mul]; exact pos

end
end RKPilot.Physical.Finite
