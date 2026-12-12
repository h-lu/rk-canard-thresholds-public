module
public import RKPilot.GeneralTableau.MatchedCollarFirstEntryObstruction

/-! The different completion in appendix_matched.tex:
def:common-completion, eq:completion-defect-extension and
eq:completion-original-agreement. The state is (base, divided height),
and the numerical increment is added to the *exact* common time map,
not to the identity or to an Euler exterior contraction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar
open scoped Topology ContDiff
noncomputable section

abbrev State := Plane × ℝ

/-- Read the endpoint of a physical affine-coordinate step in the same
divided coordinates as the source. Detuning is frozen. -/
def dividedEndpoint (φ : ℝ→ℝ) (ν : ℝ) (z p : Plane) : State :=
  ((p.1,z.2),dividedHeight φ ν p)

/-- The actual oriented RK map, not Runge--Kutta applied to the
nonlinearly divided vector field. -/
def originalMap {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ→ℝ) (w : Wing) (d ν h : ℝ) (p : State) : State :=
  dividedEndpoint φ ν p.1
    (chartOutput (oriented T w) J φ d ν (w.sign*h) p.2 p.1)

/-- The local original RK-minus-local-flow difference. F must be the
local exact flow read in divided coordinates on the field buffer. -/
def localDifference (RK F : State→State) (p : State) : State := RK p-F p

/-- For the fixed multiplication/zero base extension E, this is the
literal anchored formula of eq:completion-defect-extension. The
normal integration constant is the actual defect at the flow graph. -/
def anchoredDifference (χ Sf : Plane→ℝ) (D : State→State) (p : State) : State :=
  (χ p.1 • (D p).1,
    χ p.1*(D (p.1,Sf p.1)).2+
      ∫ s in Sf p.1..p.2, χ p.1*deriv (fun t => (D (p.1,t)).2) s)

def maskedDifference (χ : Plane→ℝ) (D : State→State) (p : State) : State :=
  χ p.1 • D p

def commonMap (F : State→State) (D : State→State) (p : State) : State := F p+D p

def graphResidual (P : State→State) (Sf : Plane→ℝ) (z : Plane) : ℝ :=
  (P (z,Sf z)).2-Sf (P (z,Sf z)).1

/-- On the reference graph the integral is exactly zero, not an
estimate requiring a derivative of the flow selector. This equality is
also valid on the face where the base cutoff is zero. -/
theorem anchored_on_graph (χ Sf : Plane→ℝ) (D : State→State) (z : Plane) :
    anchoredDifference χ Sf D (z,Sf z)=maskedDifference χ D (z,Sf z) := by
  apply Prod.ext <;> simp [anchoredDifference,maskedDifference,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]

/-- The cutoff extension commutes with the normal primitive where the
normal derivative has been admitted. This is the exact off-graph
agreement calculation, with its regularity premise made explicit. -/
theorem anchored_equals_masked {χ Sf : Plane→ℝ} {D : State→State} (z : Plane) (v : ℝ)
    (reg : ∀ s∈uIcc (Sf z) v, HasDerivAt (fun t => (D (z,t)).2)
      (deriv (fun t => (D (z,t)).2) s) s)
    (integrable : IntervalIntegrable (fun s => deriv (fun t => (D (z,t)).2) s)
      MeasureTheory.volume (Sf z) v) :
    anchoredDifference χ Sf D (z,v)=maskedDifference χ D (z,v) := by
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt reg integrable
  apply Prod.ext
  · rfl
  · change χ z*(D (z,Sf z)).2+
      (∫ s in Sf z..v, χ z*deriv (fun t => (D (z,t)).2) s)=χ z*(D (z,v)).2
    rw [intervalIntegral.integral_const_mul,ft]
    ring

/-- eq:completion-original-agreement, including the original normal
height. There is no extra exterior time-one or half-step operator. -/
theorem common_masked_agreement {χ : Plane→ℝ} {RK F : State→State}
    {p : State} (plateau : χ p.1=1) :
    commonMap F (maskedDifference χ (localDifference RK F)) p=RK p := by
  unfold commonMap maskedDifference localDifference
  rw [plateau,one_smul]
  abel

/-- At every reference-graph entrance on the plateau the literal
anchored completion equals the original RK output without assuming
off-graph derivatives of the local exact flow. -/
theorem common_anchor_agreement {χ Sf : Plane→ℝ} {RK F : State→State}
    {z : Plane} (plateau : χ z=1) :
    commonMap F (anchoredDifference χ Sf (localDifference RK F)) (z,Sf z)=RK (z,Sf z) := by
  simp only [commonMap,anchored_on_graph]
  exact common_masked_agreement plateau

/-- Away from the sampled defect the common map is just the exact
completed flow at the reference; it has no artificial Euler defect. -/
theorem common_anchor_exterior {χ Sf : Plane→ℝ} {RK F : State→State}
    {z : Plane} (zero : χ z=0) :
    commonMap F (anchoredDifference χ Sf (localDifference RK F)) (z,Sf z)=F (z,Sf z) := by
  simp [commonMap,anchored_on_graph,maskedDifference,zero]

/-- The part of eq:completion-target-aligned-factor needed for values.
It uses the exact invariance of F and a displacement in the actual
base, not just the normal component of a local truncation error. -/
theorem common_anchored_residual_bound {χ Sf : Plane→ℝ} {RK F : State→State}
    {z : Plane} {ℓ Db Dn : ℝ}
    (range : χ z∈Icc 0 1) (_Db0 : 0≤Db) (_Dn0 : 0≤Dn) (ℓ0 : 0≤ℓ)
    (invariant : (F (z,Sf z)).2=Sf (F (z,Sf z)).1)
    (slope : ∀ a b, |Sf a-Sf b|≤ℓ*‖a-b‖)
    (base : ‖(localDifference RK F (z,Sf z)).1‖≤Db)
    (normal : |(localDifference RK F (z,Sf z)).2|≤Dn) :
    |graphResidual (commonMap F (anchoredDifference χ Sf (localDifference RK F))) Sf z|≤Dn+ℓ*Db := by
  let p : State := (z,Sf z)
  let d := localDifference RK F p
  let f := F p
  let c := χ z
  have eq : commonMap F (anchoredDifference χ Sf (localDifference RK F)) p=f+c • d := by
    simp only [p,commonMap,anchored_on_graph,maskedDifference,f,c,d]
  have h : |graphResidual (commonMap F (anchoredDifference χ Sf (localDifference RK F))) Sf z|≤
      |c*d.2|+|Sf f.1-Sf (f.1+c • d.1)| := by
    unfold graphResidual
    change |(commonMap F (anchoredDifference χ Sf (localDifference RK F)) p).2-
      Sf (commonMap F (anchoredDifference χ Sf (localDifference RK F)) p).1|≤_
    rw [eq]
    change |f.2+c*d.2-Sf (f.1+c • d.1)|≤_
    rw [show f.2=Sf f.1 from invariant,
      show Sf f.1+c*d.2-Sf (f.1+c • d.1)=c*d.2+(Sf f.1-Sf (f.1+c • d.1)) by ring]
    exact abs_add_le ..
  have bn : |c*d.2|≤Dn := by
    rw [abs_mul,abs_of_nonneg range.1]
    exact (mul_le_mul_of_nonneg_right range.2 (abs_nonneg _)).trans (by simpa using normal)
  have bb : ‖f.1-(f.1+c • d.1)‖≤Db := by
    rw [show f.1-(f.1+c • d.1)=-(c • d.1) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg range.1]
    exact (mul_le_mul_of_nonneg_right range.2 (norm_nonneg _)).trans (by simpa using base)
  exact h.trans (add_le_add bn ((slope _ _).trans (mul_le_mul_of_nonneg_left bb ℓ0)))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
