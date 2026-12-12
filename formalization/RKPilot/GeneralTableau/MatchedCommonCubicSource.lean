module
public import RKPilot.GeneralTableau.MatchedCommonNormalResolvent
import all RKPilot.GeneralTableau.MatchedCollarCanonicalTransition
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCollarDefect

/-! The step-independent cubic forcing of the physical RK-minus-flow
increment on the canonical reference. In contrast to the old
quadratic cutoff forcing, this source comes from the *physical*
order-two elementary differentials, after both height division
and normal projection. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def commonCubicX (a b : ℝ) (Sf : Plane→ℝ) (z : Plane) : ℝ :=
  2*a*(Sf z)^2+b*(2*z.1*axisPartial (1,0) Sf z+1)*Sf z

def commonCubicY (ν b : ℝ) (Sf : Plane→ℝ) (z : Plane) : ℝ :=
  b*ν*Sf z*axisPartial (1,0) Sf z

/-- The limiting divided normal forcing, after removing the exact
common factor h³ν. The factor χ₀ is the *defect* cutoff, not the
field cutoff χ₁. -/
def commonCubicSource (w : Wing) (ν a b : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : ℝ :=
  χ z*w.sign^3*(commonCubicY ν b Sf z-
    (2*z.1+ν*axisPartial (1,0) Sf z)*commonCubicX a b Sf z)

theorem canonical_vector_second {ρ : Radii} (ν lam : ℝ) (p u : Plane) :
    iteratedFDeriv ℝ 2 (vector (canonicalDatum ρ) ν lam) p (fun _=>u) =
      (2*u.1^2,0) := by
  let V := vector (canonicalDatum ρ) ν lam
  have reg : ContDiff ℝ 2 V := by
    unfold V
    rw [funext (canonical_vector (ρ:=ρ) ν lam)]
    fun_prop
  let G := fun q => fderiv ℝ V q u
  let E := ContinuousLinearMap.apply ℝ Plane u
  have fd : HasFDerivAt G (E.comp (fderiv ℝ (fderiv ℝ V) p)) p :=
    E.hasFDerivAt.comp p ((reg.fderiv_right (m:=1) (by decide)).differentiable (by decide) p).hasFDerivAt
  have line : HasDerivAt (fun t : ℝ => G (p+t • u)) (2*u.1^2,0) 0 := by
    have a := ((hasDerivAt_id (0:ℝ)).mul_const u.1).const_add p.1
    have b := ((a.const_mul (2:ℝ)).mul_const u.1).sub_const u.2
    have ds := b.prodMk (hasDerivAt_const (0:ℝ) (ν*u.1))
    convert ds using 1
    · funext t
      simp only [G,V,canonical_vector_derivative,Prod.fst_add]
      rfl
    · apply Prod.ext
      · dsimp; ring
      · rfl
  have eq := fderiv_from_line fd.differentiableAt line
  rw [fd.fderiv] at eq
  rw [iteratedFDeriv_two_apply]
  exact eq

/-- Actual physical cubic defect on the canonical graph, with its
second slow factor exact. Not an RK expansion of the divided field. -/
theorem canonical_physical_cubic {ρ : Radii} {φ : ℝ→ℝ} {ν a b : ℝ}
    {Sf : Plane→ℝ} {z : Plane}
    (curve : φ z.1=z.1^2)
    (tang : z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0) :
    Cubic.defect a b (vector (canonicalDatum ρ) ν (ν*z.2))
      (chartInput φ ν (Sf z) z)=
      ν^2 • ((commonCubicX a b Sf z,commonCubicY ν b Sf z):Plane) := by
  let q := chartInput φ ν (Sf z) z
  let V := vector (canonicalDatum ρ) ν (ν*z.2)
  have vq : V q=(-ν*Sf z,ν*(z.1-ν*z.2)) := by
    unfold V q
    rw [canonical_vector]
    apply Prod.ext
    · change z.1^2-(φ z.1+ν*Sf z)=-ν*Sf z
      rw [curve]; ring
    · rfl
  have vv : fderiv ℝ V q (V q)=(ν^2*Sf z*axisPartial (1,0) Sf z,-ν^2*Sf z) := by
    rw [show fderiv ℝ V q (V q)=(2*q.1*(V q).1-(V q).2,ν*(V q).1) from canonical_vector_derivative ..,vq]
    apply Prod.ext
    · dsimp [q,chartInput,liftHeight]; linear_combination -ν*tang
    · dsimp; ring
  have chain : Cubic.chain V q=(ν^2*(2*z.1*axisPartial (1,0) Sf z+1)*Sf z,ν^3*Sf z*axisPartial (1,0) Sf z) := by
    unfold Cubic.chain
    rw [vv,show fderiv ℝ V q (ν^2*Sf z*axisPartial (1,0) Sf z,-ν^2*Sf z) =
      (2*q.1*(ν^2*Sf z*axisPartial (1,0) Sf z)-(-ν^2*Sf z),ν*(ν^2*Sf z*axisPartial (1,0) Sf z))
      from canonical_vector_derivative ..]
    apply Prod.ext <;> dsimp [q,chartInput,liftHeight] <;> ring
  have branch : Cubic.branched V q=(2*ν^2*(Sf z)^2,0) := by
    unfold Cubic.branched
    rw [show iteratedFDeriv ℝ 2 V q (fun _=>V q)=(2*(V q).1^2,0) from canonical_vector_second ..,vq]
    apply Prod.ext <;> dsimp; ring
  change Cubic.defect a b V q=_
  rw [Cubic.defect,branch,chain]
  apply Prod.ext <;> simp [commonCubicX,commonCubicY,smul_eq_mul] <;> ring

/-- Uniform five-jet budget for the explicit normalized forcing, on
the actual defect support and over all tableau coefficients in a
bounded box. All derivative estimates are in the joint (x,L)
variables. They require only the six reference jets already proved. -/
theorem uniform_common_cubic_source {U : Uniform} {w : Wing} {m B A : ℝ}
    (buf : CompletionBuffer U w m) (_B0 : 0≤B) (A0 : 0≤A) :
    ∃ Mr≥(0:ℝ), ∀ ν∈Icc (0:ℝ) 1, ∀ a b : ℝ, |a|≤A → |b|≤A →
      ∀ Sf : Plane→ℝ, boundedJointJet 6 B Sf →
        boundedJointJet 5 Mr (commonCubicSource w ν a b buf.χ₀ Sf) := by
  let Q := Icc (-(2*U.δ+2*m)) (2*U.δ+2*m) ×ˢ Icc (U.Llo-1) (U.Lhi+1)
  have compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have supp (z : Plane) (ne : buf.χ₀ z≠0) : z∈Q :=
    ⟨abs_le.mp (buf.support₀ z ne).1,(buf.support₀ z ne).2⟩
  obtain ⟨K,K1,jχ⟩ := masked_joint_jet (n:=5) compact supp (f:=fun _=>1)
    (by simpa using buf.smooth₀)
  simp only [mul_one] at jχ
  obtain ⟨X,X1,jx⟩ := masked_joint_jet (n:=5) compact supp (f:=Prod.fst)
    (buf.smooth₀.mul contDiff_fst)
  obtain ⟨Y,Y1,jxx⟩ := masked_joint_jet (n:=5) compact supp (f:=fun z=>z.1^2)
    (buf.smooth₀.mul (by fun_prop))
  let M := max 1 (max B (max K (max X Y)))
  have M1 : 1≤M := le_max_left ..
  have M0 := zero_le_one.trans M1
  have BM : B≤M := (le_max_left ..).trans (le_max_right ..)
  have KM : K≤M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have XM : X≤M := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have YM : Y≤M := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  let D := 32^3*M^4
  let Mr := 16*A*D
  refine ⟨Mr,by positivity,?_⟩
  intro ν hn a b ha hb Sf jet
  have v := jet_mono' jet (show (5:ℕ)≤6 by decide) BM
  have vx := jet_mono' (axis_partial_jet (d:=(1,0)) (by norm_num [Prod.norm_def]) jet) le_rfl BM
  have cj := jet_mono' jχ le_rfl KM
  have xj := jet_mono' jx le_rfl XM
  have xxj := jet_mono' jxx le_rfl YM
  refine jet_from_points fun z=>?_
  have two : (2:ℝ)^5=32 := by norm_num
  have pow2 : 0≤(32:ℝ)*M*M := by positivity
  have pow3 : 0≤(32:ℝ)*((32:ℝ)*M*M)*M := by positivity
  have j₁ := ((jet_point xj z).mul (jet_point v z)).mul (jet_point v z)
  have j₂ := (jet_point xj z).mul (jet_point v z)
  have j₃ := ((jet_point xxj z).mul (jet_point v z)).mul (jet_point vx z)
  have j₄ := (((jet_point cj z).mul (jet_point v z)).mul (jet_point v z)).mul (jet_point vx z)
  have j₅ := (((jet_point xj z).mul (jet_point v z)).mul (jet_point vx z)).mul (jet_point vx z)
  simp only [two,max_eq_right M0,max_eq_right pow2,max_eq_right pow3] at j₁ j₂ j₃ j₄ j₅
  have l2 : 32*M*M≤D := by
    dsimp [D]
    have h := mul_le_mul_of_nonneg_left M1 M0
    have h' := mul_le_mul_of_nonneg_left h (show 0≤M^2 by positivity)
    nlinarith only [h,h',M0,M1]
  have l3 : 32*(32*M*M)*M≤D := by
    calc 32*(32*M*M)*M=32^2*M^3 := by ring
      _≤32^3*(M^3*1) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _≤D := by
        dsimp [D]
        have e := mul_le_mul_of_nonneg_left M1 (show 0≤(32:ℝ)^3*M^3 by positivity)
        nlinarith only [e]
  have l4 : 32*(32*(32*M*M)*M)*M≤D := by dsimp [D]; ring_nf; rfl
  have D0 : 0≤D := by positivity
  have sgn : |w.sign^3|=1 := by cases w <;> norm_num [Wing.sign]
  have scale {f : Plane→ℝ} (j : FiniteJetBound 5 D f z) (a' c' : ℝ)
      (hb' : |a'|≤c') :
      FiniteJetBound 5 (c'*D) (fun p=>a' • f p) z :=
    (j.smul a').mono le_rfl (mul_le_mul_of_nonneg_right hb' D0)
  have a4 : |-(w.sign^3)*(4*a)|≤4*A := by rw [abs_mul,abs_neg,sgn,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]; linarith
  have b2 : |-(w.sign^3)*(2*b)|≤2*A := by rw [abs_mul,abs_neg,sgn,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have b4 : |-(w.sign^3)*(4*b)|≤4*A := by rw [abs_mul,abs_neg,sgn,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]; linarith
  have an : |-(w.sign^3)*(2*a*ν)|≤2*A := by
    rw [abs_mul,abs_neg,sgn,one_mul,abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith only [mul_le_mul ha hn.2 hn.1 A0]
  have bn : |-(w.sign^3)*(2*b*ν)|≤2*A := by
    rw [abs_mul,abs_neg,sgn,one_mul,abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith only [mul_le_mul hb hn.2 hn.1 A0]
  have j1 := scale (j₁.mono le_rfl l3) (-(w.sign^3)*(4*a)) (4*A) a4
  have j2 := scale (j₂.mono le_rfl l2) (-(w.sign^3)*(2*b)) (2*A) b2
  have j3 := scale (j₃.mono le_rfl l3) (-(w.sign^3)*(4*b)) (4*A) b4
  have j4 := scale (j₄.mono le_rfl l4) (-(w.sign^3)*(2*a*ν)) (2*A) an
  have j5 := scale (j₅.mono le_rfl l4) (-(w.sign^3)*(2*b*ν)) (2*A) bn
  have eq : commonCubicSource w ν a b buf.χ₀ Sf =
      (fun p =>
        (-(w.sign^3)*(4*a)) • (buf.χ₀ p*p.1*Sf p*Sf p)+
        (-(w.sign^3)*(2*b)) • (buf.χ₀ p*p.1*Sf p)+
        (-(w.sign^3)*(4*b)) • (buf.χ₀ p*p.1^2*Sf p*axisPartial (1,0) Sf p)+
        (-(w.sign^3)*(2*a*ν)) • (buf.χ₀ p*Sf p*Sf p*axisPartial (1,0) Sf p)+
        (-(w.sign^3)*(2*b*ν)) • (buf.χ₀ p*p.1*Sf p*axisPartial (1,0) Sf p*axisPartial (1,0) Sf p)) := by
    funext p
    simp only [commonCubicSource,commonCubicX,commonCubicY,smul_eq_mul]
    ring
  rw [eq]
  refine ((((j1.add j2).add j3).add j4).add j5).mono le_rfl ?_
  dsimp [Mr]
  nlinarith only [mul_nonneg A0 D0]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
