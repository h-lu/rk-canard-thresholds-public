module
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedCorrection
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! First joint base jets of the physical affine-scaled stage
polynomial along the actual corrected graph. The tangency
identity supplies the additional ν factor in A F; the quadratic
term retains its literal ν factor. No divided-field RK method
or limiting graph substitutes for the scaled stages. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def affineGraphConstant (ν : ℝ) (S : Plane→ℝ) (z : Plane) : Plane :=
  scaledRateConstant ν (z,S z)

def affineGraphLinear (ν : ℝ) (z u : Plane) : Plane :=
  scaledRateLinear ν (z,0) u

def affineGraphQuadratic (ν : ℝ) (u : Plane) : Plane :=
  scaledRateQuadratic ν u

theorem affine_graph_rate_split (ν : ℝ) (S : Plane→ℝ) (z u : Plane) :
    scaledStageRate ν (z,S z) u=
      affineGraphConstant ν S z+
        (affineGraphLinear ν z u+affineGraphQuadratic ν u) :=
  scaled_rate_split ν (z,S z) u

theorem affine_graph_linear_sub (ν : ℝ) (z u v : Plane) :
    affineGraphLinear ν z (u-v)=affineGraphLinear ν z u-affineGraphLinear ν z v :=
  scaled_rate_linear_sub ν (z,0) u v

theorem affine_graph_linear_add (ν : ℝ) (z u v : Plane) :
    affineGraphLinear ν z (u+v)=affineGraphLinear ν z u+affineGraphLinear ν z v := by
  apply Prod.ext <;> dsimp [affineGraphLinear,scaledRateLinear] <;> ring

theorem affine_graph_linear_smul (ν : ℝ) (z : Plane) (u : Plane) (a : ℝ) :
    affineGraphLinear ν z (a • u)=a • affineGraphLinear ν z u :=
  scaled_rate_linear_smul ν (z,0) u a

theorem affine_graph_quadratic_smul (ν a : ℝ) (u : Plane) :
    affineGraphQuadratic ν (a • u)=a^2 • affineGraphQuadratic ν u := by
  apply Prod.ext <;> simp [affineGraphQuadratic,scaledRateQuadratic,smul_eq_mul]
  ring

theorem affine_graph_x_first_jet {P : ℝ} {z : Plane} (P1 : 1≤P) (hz : |z.1|≤P) :
    FiniteJetBound 1 P (Prod.fst : Plane→ℝ) z :=
  FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
    ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u=>by rw [one_mul]; exact norm_fst_le u)).trans P1) hz 1

/-- A applies to a graph-parametrized increment, so the base
derivative of the coefficient 2x is included. -/
theorem affine_graph_linear_first_jet {ν P J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (j : FiniteJetBound 1 J f z) :
    FiniteJetBound 1 ((4*P+1)*J) (fun u=>affineGraphLinear ν u (f u)) z := by
  have P0 := zero_le_one.trans P1
  have J0 := (norm_nonneg _).trans j.value
  have x := affine_graph_x_first_jet P1 hz
  have u := firstJet_fst j
  have v := firstJet_snd j
  have a := (scalar_product_first_jet x u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at a
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have h := (a.sub v).mono le_rfl (by ring_nf; rfl : 2*(2*P*J)+J≤(4*P+1)*J)
  have k := b.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0] :
    ν*J≤(4*P+1)*J)
  refine (h.prodMk k).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · change (2:ℝ)*(u.1*(f u).1)-(f u).2=2*u.1*(f u).1-(f u).2
    ring
  · rfl

/-- Keep exactly the small quadratic coefficient instead of
discarding ν≤1 in the quadratic first-jet product rule. -/
theorem affine_graph_quadratic_first_jet {ν J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (j : FiniteJetBound 1 J f z) :
    FiniteJetBound 1 (2*ν*J^2) (fun u=>affineGraphQuadratic ν (f u)) z := by
  have J0 := (norm_nonneg _).trans j.value
  have a := (scalar_product_first_jet (firstJet_fst j) (firstJet_fst j)).smul ν
  rw [abs_of_nonneg ν0] at a
  have b : FiniteJetBound 1 (2*ν*J^2) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 1 z
  refine ((a.mono le_rfl (by ring_nf; rfl)).prodMk b).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · change ν*((f u).1*(f u).1)=ν*(f u).1^2
    ring
  · rfl

theorem affine_graph_quadratic_difference_jet {ν J M C : ℝ} {z : Plane} {f g : Plane→Plane}
    (ν0 : 0≤ν) (fj : FiniteJetBound 1 J f z) (gj : FiniteJetBound 1 M g z)
    (dj : FiniteJetBound 1 C (fun u=>f u-g u) z) :
    FiniteJetBound 1 (2*ν*C*(J+M)) (fun u=>affineGraphQuadratic ν (f u)-affineGraphQuadratic ν (g u)) z := by
  have J0 := (norm_nonneg _).trans fj.value
  have M0 := (norm_nonneg _).trans gj.value
  have C0 := (norm_nonneg _).trans dj.value
  have a := (scalar_product_first_jet (firstJet_fst dj) ((firstJet_fst fj).add (firstJet_fst gj))).smul ν
  rw [abs_of_nonneg ν0] at a
  have b : FiniteJetBound 1 (2*ν*C*(J+M)) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 1 z
  refine ((a.mono le_rfl (by ring_nf; rfl)).prodMk b).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · dsimp [affineGraphQuadratic,scaledRateQuadratic]
    ring
  · change (0:ℝ)=0-0
    ring

def affineTangencyBudget (P B M : ℝ) : ℝ :=
  2*B^2+B+(4*P+1)*M

/-- Tangency is retained on an open neighborhood of the actual
agreement point. The small first jet of A F on the corrected
graph uses the derivative of that exact tangency equation and
the C¹ bound of the actual h-independent correction. -/
theorem corrected_affine_tangent_first_jet {ν h P B M : ℝ} {Sf V : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h1 : h^2≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (B0 : 0≤B) (M0 : 0≤M) (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (tang : ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    FiniteJetBound 1 (ν*affineTangencyBudget P B M)
      (fun u=>affineGraphLinear ν u (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u)) z := by
  let sx := axisPartial (1,0) Sf
  let e := ν*h^2
  let A := affineGraphLinear ν
  let F := affineGraphConstant ν (correctedReferenceGraph Sf V ν h)
  have e0 : 0≤e := by positivity
  have sp := jet_point (jet_mono' ref (by decide : 1≤6) le_rfl) z
  have xp := jet_point (jet_mono' (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref)
    (by decide : 1≤5) le_rfl) z
  have prod := scalar_product_first_jet sp xp
  have qj := (prod.mono le_rfl (show 2*B*B≤2*B^2+B by nlinarith only [B0])).prodMk
    (sp.neg.mono le_rfl (show B≤2*B^2+B by nlinarith only [sq_nonneg B]))
  have v := jet_point (jet_mono' vj (by decide : 1≤4) le_rfl) z
  have v0 : FiniteJetBound 1 M (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; exact M0) 1 z
  have j := affine_graph_linear_first_jet ν0 ν1 P1 hz (v.neg.prodMk v0)
  have a := qj.smul ν
  have b := j.smul e
  rw [abs_of_nonneg ν0] at a
  rw [abs_of_nonneg e0] at b
  have le : ν*(2*B^2+B)+e*((4*P+1)*M)≤ν*affineTangencyBudget P B M := by
    have s := mul_le_mul_of_nonneg_right h1 (show 0≤ν*((4*P+1)*M) by positivity)
    unfold affineTangencyBudget
    dsimp [e]
    nlinarith only [s]
  refine ((a.add b).mono le_rfl le).congr_eventuallyEq (tang.mono fun u hu=>?_)
  change ν • (Sf u*sx u,-Sf u)+e • A u (-V u,0)=A u (F u)
  apply Prod.ext
  · dsimp [A,F,sx,e,affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant,correctedReferenceGraph]
    linear_combination hu
  · dsimp [A,F,e,affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant,correctedReferenceGraph]
    ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
