module
public import RKPilot.GeneralTableau.MatchedCommonCubicSource
public import RKPilot.GeneralTableau.CommonGeometryShield
import all RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.StageMap

/-! Retain the cubic coefficient, not just the O(h³r⁴) bound of R08.
The comparison ball may be larger than the original stage ball.
Its continued stage solution is identified with the original output
by the already proved physical branch and stage uniqueness. No
physical stage region, entrance or source point is changed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Exact leading cubic increment of the actual reference step in
physical coordinates. The comparison ball is only a proof device;
the output still uses the original chart solve with radius d. -/
theorem canonical_reference_physical_expansion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {w : Wing} {φ : ℝ→ℝ} {m d D r H K Kf Bt B A W : ℝ}
    {buf : CompletionBuffer U w m} {κ : ℝ} {Sf : Plane→ℝ} {g : Plane→ℝ→Plane}
    (valid : U.valid) (ms : m≤U.δ/512) (rp : 0<r) (r1 : r≤1) (Hp : 0<H)
    (Dp : 0<D) (dD : d≤D) (K0 : 0≤K) (Kf1 : 1≤Kf) (Bt1 : 1≤Bt)
    (A0 : 0≤A) (B0 : 0≤B) (W0 : 0≤W)
    (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (room : ∀ x v, |x|≤2*U.δ+3*m → |v|≤A → ‖((x,x^2+r^2*v):Plane)‖≤D/2)
    (jet : ∀ L, |L|≤W → ∀ p, ‖p‖≤D → JetBound (𝕜:=ℝ) 4 Kf (vector (canonicalDatum ρ) (r^2) (r^2*L)) p)
    (det : ∀ L∈Icc (U.Llo-1) (U.Lhi+1), |L|≤W)
    (ref : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A)
    (tangent : ∀ z, buf.χ₁ z≠0 →
      z.1-r^2*z.2+2*z.1*Sf z+r^2*Sf z*axisPartial (1,0) Sf z=0)
    (path : ReferenceTimePaths w (r^2) κ H K buf.χ₁ Sf g)
    (move : 2*H*K≤min m (1/32:ℝ))
    (small : 2*H*Bt*Kf≤1/2) (stay : 2*H*Bt*Kf≤D/4) (flSmall : H*Kf≤1/2)
    (outRoom : H*Bt*Kf≤U.δ/4)
    (ord : orderTwo (oriented T w)) (row : A06.RowBound (oriented T w).1 Bt)
    (wt : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (actual : ∀ h∈Ioc 0 H, ∀ z, buf.χ₀ z≠0 →
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*z.2)) (ball 0 d)
        w.sign h (chartInput φ (r^2) (Sf z) z)
          (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) (Sf z) z)) :
    let E := cubicDefectBound Kf Bt H (A+3*U.δ+W) (A*(B+1))
    ∀ h∈Ioc 0 H, ∀ z, buf.χ₀ z≠0 →
      let out := chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) (Sf z) z
      let u := g z h
      let p : Plane := (u.1,u.1^2+r^2*Sf u)
      let a := Cubic.alpha (oriented T w)
      let b := Cubic.beta (oriented T w)
      ‖out-p-(h^3*r^4) • ((w.sign^3*commonCubicX a b Sf z,w.sign^3*commonCubicY (r^2) b Sf z):Plane)‖≤
        E*h^4*r^4 ∧
      |out.1-z.1|≤h*Bt*Kf ∧ |out.1|≤3*U.δ ∧ |u.1|≤3*U.δ := by
  let ν := r^2
  let E := cubicDefectBound Kf Bt H (A+3*U.δ+W) (A*(B+1))
  have νp : 0<ν := sq_pos_of_pos rp
  have ν1 : ν≤1 := pow_le_one₀ rp.le r1
  have δp := valid.1
  dsimp only
  intro h hh z hz
  have support := buf.support₀ z hz
  have lbd := det _ support.2
  have sign : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have sq : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  have m0 : 0≤m := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Hp.le) K0).trans (move.trans (min_le_left ..))
  have src : buf.χ₁ z=1 := buf.buffer z hz z (by rw [sub_self,norm_zero]; exact le_min m0 (by norm_num))
  have travel {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) :
      ‖g z t-z‖≤min m (1/32:ℝ) :=
    ((path.travel z t ht).trans (mul_le_mul_of_nonneg_left
      (show |t|≤2*H from abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩) K0)).trans (by linarith only [move])
  have xRoom {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) : |(g z t).1|≤2*U.δ+3*m := by
    have b := abs_add_le ((g z t).1-z.1) z.1
    rw [sub_add_cancel] at b
    have d := (norm_fst_le (g z t-z)).trans ((travel ht).trans (min_le_left ..))
    change |(g z t).1-z.1|≤m at d
    linarith only [b,d,support.1]
  have one {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) : buf.χ₁ (g z t)=1 := buf.buffer z hz _ (travel ht)
  have sbd : |axisPartial (1,0) Sf z|≤B := by
    have a := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref
    simpa [norm_iteratedFDeriv_zero] using a.2 z 0 (by decide)
  let q := chartInput φ ν (Sf z) z
  let V := vector (canonicalDatum ρ) ν (ν*z.2)
  have φq := curve z.1 (by linarith only [support.1,ms,δp])
  have qroom : ‖q‖≤D/2 := by
    unfold q chartInput liftHeight; rw [φq]
    exact room z.1 (Sf z) (by linarith only [support.1,m0]) (strip z)
  have rates := canonical_reference_slow_scales (ρ:=ρ) (φ:=φ) (ν:=ν) (Sf:=Sf)
    νp.le ν1 A0 B0 φq (show |z.1|≤3*U.δ by linarith only [support.1,ms,δp]) lbd
    (strip z) sbd (tangent z (by rw [src]; norm_num))
  let γ := fun t : ℝ =>
    let p := g z (w.sign*t)
    (p.1,p.1^2+ν*Sf p)
  have γ0 : γ 0=q := by simp [γ,path.initial,q,chartInput,liftHeight,φq]
  have γode (t : ℝ) (ht : t∈Icc (-2*H) (2*H)) :
      ‖γ t‖≤3*D/4 ∧ HasDerivAt γ (V (γ t)) t := by
    have st : w.sign*t∈Icc (-2*H) (2*H) := by
      have b : |w.sign*t|≤2*H := by rw [abs_mul,sign,one_mul]; exact abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩
      exact ⟨by linarith only [(abs_le.mp b).1],(abs_le.mp b).2⟩
    let p := g z (w.sign*t)
    have val := room p.1 (Sf p) (xRoom st) (strip p)
    refine ⟨val.trans (by linarith only [Dp]),?_⟩
    have b := path.base z (w.sign*t) st
    have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ b
    have af : HasDerivAt (fun s : ℝ => (g z (w.sign*s)).1) (-ν*Sf p) t := by
      have a' := a.comp t ((hasDerivAt_id t).const_mul w.sign)
      convert a' using 1
      · rfl
      · dsimp [completedGraphBase,p]
        rw [one st]; dsimp [ν]; cases w <;> simp [Wing.sign]
    have n := (path.normal z (w.sign*t) st).comp t ((hasDerivAt_id t).const_mul w.sign)
    have nf : HasDerivAt (fun s : ℝ => Sf (g z (w.sign*s)))
        (p.1-ν*p.2+2*p.1*Sf p) t := by
      convert n using 1
      · rfl
      · dsimp [canonicalCompletedField,p]
        rw [one st]; dsimp [ν]; cases w <;> simp [Wing.sign]
    have der := af.prodMk ((af.fun_pow 2).add (nf.const_mul ν))
    rw [show V (γ t)=(-ν*Sf p,ν*(p.1-ν*z.2)) by
      unfold V; rw [canonical_vector]; dsimp [γ,p]
      apply Prod.ext
      · dsimp; ring
      · rfl]
    convert der using 1
    rw [show p.2=z.2 from path.frozen z (w.sign*t) st]
    dsimp [p]
    apply Prod.ext
    · rfl
    · dsimp; ring
  let τ := w.sign*h
  have τabs : |τ|=h := by rw [show τ=w.sign*h from rfl,abs_mul,sign,one_mul,abs_of_pos hh.1]
  have τH : τ∈Icc (-H) H := abs_le.mp (τabs ▸ hh.2)
  obtain ⟨s,law⟩ := real_stage_cubic_defect (T:=oriented T w) ord Dp Kf1 Bt1 Hp rp.le r1
    (by positivity : 0≤A+3*U.δ+W) (by positivity : 0≤A*(B+1)) row wt
    (fun u hu => (jet z.2 lbd u hu).regular) (jet z.2 lbd)
    small stay flSmall q qroom rates.1 (by simpa [ν,show (r^2)^2=r^4 by ring] using rates.2) γ γ0 γode
  let out := chartOutput (oriented T w) (canonicalDatum ρ) φ d ν τ (Sf z) z
  have oe : out=s.out τ := by
    apply (s.branch_iff sign hh.1.le (by linarith only [Hp,hh.2]) out).mp
    exact CommonGeometry.branch_mono (ball_subset_ball dD) (actual h hh z hz)
  have cf := canonical_physical_cubic (ρ:=ρ) (a:=Cubic.alpha (oriented T w))
    (b:=Cubic.beta (oriented T w)) (ν:=ν) (Sf:=Sf) φq (tangent z (by rw [src]; norm_num))
  have fτ : γ τ=((g z h).1,(g z h).1^2+ν*Sf (g z h)) := by
    dsimp [γ,τ]; rw [show w.sign*(w.sign*h)=h by rw [←mul_assoc,←pow_two,sq,one_mul]]
  have fh : h∈Icc (-2*H) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  have est := law τ τH
  rw [←oe,τabs,fτ,show Cubic.defect (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) V q =
    ν^2 • ((commonCubicX (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) Sf z,
      commonCubicY ν (Cubic.beta (oriented T w)) Sf z):Plane) from cf] at est
  have derEq : τ^3 • (ν^2 • ((commonCubicX (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) Sf z,
      commonCubicY ν (Cubic.beta (oriented T w)) Sf z):Plane)) =
    (h^3*r^4) • ((w.sign^3*commonCubicX (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) Sf z,
      w.sign^3*commonCubicY ν (Cubic.beta (oriented T w)) Sf z):Plane) := by
    apply Prod.ext <;> simp [τ,ν,smul_eq_mul] <;> ring
  rw [derEq] at est
  have fbd (u : Plane) (hu : ‖u‖≤D) : ‖V u‖≤Kf := by
    simpa [norm_iteratedFDeriv_zero] using (jet z.2 lbd u hu).2 0 (by decide)
  have at2H : |τ|≤2*H := by rw [τabs]; linarith only [Hp,hh.2]
  have bd : ‖out-q‖≤h*Bt*Kf := by
    rw [oe,StagePath.out,stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,τabs]
    have a := weighted_sum (oriented T w).2.1 (fun i => V (s.stages τ i)) wt
      (zero_le_one.trans Kf1) (fun i => fbd _ ((norm_le_pi_norm _ i).trans (s.inside _ at2H).le))
    exact (mul_le_mul_of_nonneg_left a hh.1.le).trans_eq (by ring)
  have out0 : |out.1-z.1|≤h*Bt*Kf := (norm_fst_le (out-q)).trans bd
  have outx : |out.1|≤3*U.δ := by
    have b := abs_add_le (out.1-z.1) z.1
    rw [sub_add_cancel] at b
    have bsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 (zero_le_one.trans Bt1)) (zero_le_one.trans Kf1)
    linarith only [b,out0,bsmall,outRoom,support.1,ms,δp]
  have flx : |(g z h).1|≤3*U.δ := by linarith only [xRoom fh,ms,δp]
  exact ⟨est,out0,outx,flx⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
