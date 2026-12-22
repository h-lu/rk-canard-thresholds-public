module
public import RKPilot.GeneralTableau.GraphInverse
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! The complete space of bounded Lipschitz test graphs on the whole collar base. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Physical BoundedContinuousFunction
open scoped BoundedContinuousFunction
noncomputable section

variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {A k m ℓ h : ℝ}

/-- Two-sided invariance of an entire graph in the closed strip. The last
condition gives a predecessor over each base target. -/
def invariantStripGraph (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (A : ℝ)
    (S : Plane → ℝ) : Prop :=
  (∀ z, |S z| ≤ A) ∧ (∀ z, S (baseOnGraph E S z) = P z (S z)) ∧
    Function.Surjective (baseOnGraph E S)

/-- On a periodic lift, translating a two-sided invariant graph gives another
such graph. Uniqueness on the plane gives the period of the selected height. -/
theorem invariantStripGraph.periodic {S : Plane → ℝ} (inv : invariantStripGraph E P A S)
    (unique : ∀ Q, invariantStripGraph E P A Q → Q = S)
    (a : Plane) (base : ∀ v z, E v (z+a) = E v z+a) (normal : ∀ z v, P (z+a) v = P z v) :
    ∀ z, S (z+a) = S z := by
  let Q := fun z => S (z+a)
  have shift (z : Plane) : baseOnGraph E S (z+a) = baseOnGraph E Q z+a := base _ z
  have translated : invariantStripGraph E P A Q := by
    refine ⟨fun z => inv.1 (z+a),fun z => ?_,fun y => ?_⟩
    · change S (baseOnGraph E Q z+a) = P z (S (z+a))
      rw [← shift,inv.2.1,normal]
    · obtain ⟨x,hx⟩ := inv.2.2 (y+a)
      refine ⟨x-a,add_right_cancel (b := a) ?_⟩
      rw [← shift,sub_add_cancel,hx]
  exact fun z => congrFun (unique Q translated) z

private def testGraphs (A ℓ : ℝ) : Set (Plane →ᵇ ℝ) :=
  {S | (∀ z, |S z| ≤ A) ∧ graphSlope ℓ S}

private theorem closed_testGraphs (A ℓ : ℝ) : IsClosed (testGraphs A ℓ) := by
  have ev (z : Plane) := (BoundedContinuousFunction.lipschitz_eval_const (β := ℝ) z).continuous
  change IsClosed ({S : Plane →ᵇ ℝ | ∀ z, |S z| ≤ A} ∩
    {S : Plane →ᵇ ℝ | ∀ z x, |S z-S x| ≤ ℓ*‖z-x‖})
  simp only [Set.ofPred_forall]
  exact (isClosed_iInter fun z => isClosed_le (ev z).abs continuous_const).inter
    (isClosed_iInter fun z => isClosed_iInter fun x => isClosed_le ((ev z).sub (ev x)).abs continuous_const)

private instance : CompleteSpace ↥(testGraphs A ℓ) := (closed_testGraphs A ℓ).isComplete.completeSpace_coe

/-- Uniform distance between the two reparametrized bounded graphs at a
common output base, with the coefficient from the physical normal row. -/
theorem GraphStep.dist_image_le {S Q GS GQ : Plane →ᵇ ℝ} {e f : Plane ≃ₜ Plane}
    (s : GraphStep E P k m ℓ S e) (t : GraphStep E P k m ℓ Q f) (rate : 0 ≤ m+ℓ*k)
    (hs : ∀ y, GS y = imageGraph P S e y) (hq : ∀ y, GQ y = imageGraph P Q f y) :
    dist GS GQ ≤ (m+ℓ*k)*dist S Q := by
  apply (BoundedContinuousFunction.dist_le (mul_nonneg rate dist_nonneg)).mpr
  intro y
  rw [hs,hq,Real.dist_eq]
  exact (s.compare t y).trans (mul_le_mul_of_nonneg_left
    (BoundedContinuousFunction.dist_coe_le_dist (f := S) (g := Q) _) rate)

/-- Uniqueness among all bounded two-sided invariant strip graphs. Only the
reference graph needs a slope bound for this comparison. -/
theorem GraphStep.unique_invariant {S Q : Plane → ℝ} {e : Plane ≃ₜ Plane}
    (step : GraphStep E P k m ℓ S e) (strip : ∀ z, |S z| ≤ A)
    (fixed : ∀ y, imageGraph P S e y = S y) (shrink : m+ℓ*k < 1) (rate : 0 ≤ m+ℓ*k)
    (other : invariantStripGraph E P A Q) : Q = S := by
  let M := ⨆ z, |Q z-S z|
  have bdd : BddAbove (Set.range (fun z => |Q z-S z|)) :=
    ⟨A+A,by rintro _ ⟨z,rfl⟩; exact (abs_sub ..).trans (add_le_add (other.1 z) (strip z))⟩
  have point (z : Plane) : |Q z-S z| ≤ M := le_ciSup bdd z
  have con : M ≤ (m+ℓ*k)*M := by
    apply ciSup_le
    intro y
    obtain ⟨z,rfl⟩ := other.2.2 y
    rw [other.2.1]
    have v := step.vertical z (Q z)
    rw [fixed] at v
    exact v.trans (mul_le_mul_of_nonneg_left (point z) rate)
  have nonpos : M ≤ 0 := by
    by_contra! pos
    exact (not_lt_of_ge con) (lt_of_lt_of_eq (mul_lt_mul_of_pos_right shrink pos) (one_mul M))
  funext z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((point z).trans nonpos))

/-- The graph operator is a contraction in the uniform metric with the exact
factor m+ℓk. Its fixed point has a unique predecessor and lies in the inward strip. -/
theorem invariant_of_graph_steps (ap : 0 ≤ A) (lp : 0 ≤ ℓ) (hp : 0 ≤ h)
    (rate : 0 ≤ m+ℓ*k) (shrink : m+ℓ*k < 1)
    (keep : ∀ z v, |v| ≤ A → |P z v| ≤ A-h)
    (steps : ∀ S : Plane → ℝ, graphSlope ℓ S → ∃ e, GraphStep E P k m ℓ S e) :
    ∃ S : Plane → ℝ, graphSlope ℓ S ∧ (∀ z, |S z| ≤ A-h) ∧ invariantStripGraph E P A S ∧
      ∀ Q, invariantStripGraph E P A Q → Q = S := by
  let space := ↥(testGraphs A ℓ)
  have get (S : space) := steps S.val S.property.2
  choose e step using get
  let image (S : space) := imageGraph P S.val (e S)
  have tight (S : space) (y : Plane) : |image S y| ≤ A-h :=
    keep _ _ (S.property.1 _)
  have bound (S : space) (y : Plane) : |image S y| ≤ A := (tight S y).trans (sub_le_self _ hp)
  let transform (S : space) : space := by
    have lip : LipschitzWith ⟨ℓ,lp⟩ (image S) := LipschitzWith.of_dist_le_mul fun z x => by
      change |image S z-image S x| ≤ ℓ*dist z x
      rw [dist_eq_norm]
      exact (step S).slope z x
    let g := BoundedContinuousFunction.mkOfBound ⟨image S,lip.continuous⟩ (A+A)
      (fun z x => (abs_sub ..).trans (add_le_add (bound S z) (bound S x)))
    exact ⟨g,bound S,(step S).slope⟩
  have contraction : ContractingWith ⟨m+ℓ*k,rate⟩ transform := by
    refine ⟨shrink,LipschitzWith.of_dist_le_mul fun S Q => ?_⟩
    change dist (transform S).val (transform Q).val ≤ (m+ℓ*k)*dist S.val Q.val
    exact (step S).dist_image_le (step Q) rate (fun _ => rfl) (fun _ => rfl)
  let _ : Nonempty space := ⟨⟨BoundedContinuousFunction.const Plane 0,
    fun z => by simpa using ap,fun z x => by simpa using mul_nonneg lp (norm_nonneg (z-x))⟩⟩
  let S := contraction.fixedPoint transform
  have fix : transform S = S := contraction.fixedPoint_isFixedPt
  have fixed (y : Plane) : imageGraph P S.val (e S) y = S.val y :=
    congrArg (fun Q : space => Q.val y) fix
  have inv : invariantStripGraph E P A S.val := by
    refine ⟨S.property.1,fun z => ?_,fun y => ⟨(e S).symm y,?_⟩⟩
    · rw [← (step S).inverse.forward,← fixed,imageGraph_at]
    · rw [← (step S).inverse.forward,Homeomorph.apply_symm_apply]
  exact ⟨S.val,S.property.2,fun y => (fixed y) ▸ tight S y,inv,
    fun Q => (step S).unique_invariant S.property.1 fixed shrink rate⟩

end
end RKPilot.SmallStep.CompactFold
