module
public import RKPilot.GeneralTableau.MatchedCommonCubicResidual
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! R09: the exact characteristic normal resolvent and step-independent
physical cubic forcing on the same R08 reference completion. The final
value relation is at every actual output of the reference step, with
the normal correction propagated by the continuous reference
characteristics. It does not assert a numerical secant, invariant
numerical graph, or graph-transform derivative bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Restriction of the time window keeps the very same paths. -/
theorem reference_paths_shrink {w : Wing} {ν κ H H' K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (small : H'≤H)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g) :
    ReferenceTimePaths w ν κ H' K χ Sf g := by
  have sub : Icc (-2*H') (2*H') ⊆ Icc (-2*H) (2*H) :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨paths.initial,fun z t ht=>paths.base z t (sub ht),
    fun z t ht=>paths.normal z t (sub ht),fun z t ht=>paths.frozen z t (sub ht),
    fun z t ht=>paths.travel z t (sub ht)⟩

/-- Conversion of a divided-height residual to the original physical
height at the same abscissa. This pays an additional factor ν=r²,
including when a linear characteristic correction is subtracted. -/
theorem physical_normal_residual_readback (φ : ℝ→ℝ) {ν x v s d A : ℝ}
    (ν0 : 0≤ν) (bd : |v-s-d|≤A) :
    |(liftHeight φ ν x v).2-(liftHeight φ ν x (s+d)).2|≤ν*A := by
  change |φ x+ν*v-(φ x+ν*(s+d))|≤_
  rw [show φ x+ν*v-(φ x+ν*(s+d))=ν*(v-s-d) by ring,abs_mul,abs_of_nonneg ν0]
  exact mul_le_mul_of_nonneg_left bd ν0

/-- Strengthening of the exact R08 reference data with the actual
continuous normal coefficients, inverse, and physical cubic expansion.
Here V is chosen before h. The corrected relation subtracts a
continuous-characteristic linear correction, not a correction of an
unconstructed numerical invariant graph. -/
def ActualCommonNormalResolvent {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ C>0, ∃ K≥(1:ℝ), ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ margin>0, margin≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w margin,
    ∃ γ>0, ∃ Mb≥0, ∃ Mc≥1, ∃ M≥1, ∃ MR≥0, ∃ Cr>0,
    let U' := bridgeAdmissionGeometry U cap
    U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ t, |t|≤3*U.δ → φ t=t^2) ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection) (g : Wing→Plane→ℝ→Plane),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L => φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H K (buf w).χ₁ (Sf w) (g w) ∧
        boundedJointJet 5 (r^2*M) (completedBaseSpeed w (r^2) (buf w).χ₁ (Sf w)) ∧
        NormalResolventData w (r^2) old.κ H K γ Mb Mc (buf w).χ₁ (Sf w) (g w) ∧
        (∀ z v, (buf w).χ₁ z=1 →
          canonicalCompletedField w (r^2) old.κ (buf w).χ₁ (Sf w) z v=
            dividedPhysicalRate J φ w (r^2) z v) ∧
        (∀ z v, (buf w).χ₁ z=0 →
          canonicalCompletedField w (r^2) old.κ (buf w).χ₁ (Sf w) z v=
            (r^2*w.sign,r^2*w.sign*axisPartial (1,0) (Sf w) z-old.κ*(v-Sf w z)))) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 (resolventSupBudget γ Mb Mc MR) (V w) ∧
          (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=R3 z) ∧
          ∀ h∈Icc 0 H, ∀ z,
            V w z-normalTransport c (g w) h (V w) z=
              (∫ t in 0..h, normalTransport c (g w) t R3 z) ∧
            |V w z-normalTransport c (g w) h (V w) z-h*R3 z|≤MR*(K+Mc)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
        let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
          (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
        let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
        let RK := originalMap (F.atParam θ) J φ w d (r^2) h
        let time := referenceTimeMap (Sf w) (g w) h
        let D := referenceIncrement (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
        let P := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
        (∀ z : Plane, ‖(D z).1‖≤C*h^3*r^4 ∧
          |(D z).2|≤(1+6*U.δ)*C*h^3*r^2 ∧
          |(P z).2-Sf w (P z).1|≤(1+6*U.δ+B)*C*h^3*r^2 ∧
          |(P z).2-Sf w (P z).1-h^3*r^2*R3 (P z).1|≤Cr*h^4*r^2 ∧
          |(P z).2-Sf w (P z).1-r^2*h^2*(V w (P z).1-
              normalTransport c (g w) h (V w) (P z).1)|≤Cr*h^4*r^2 ∧
          |(liftHeight φ (r^2) (P z).1.1 (P z).2).2-
            (liftHeight φ (r^2) (P z).1.1 (Sf w (P z).1)).2|≤(1+6*U.δ+B)*C*h^3*r^4 ∧
          |(liftHeight φ (r^2) (P z).1.1 (P z).2).2-
            (liftHeight φ (r^2) (P z).1.1 (Sf w (P z).1+r^2*h^2*(V w (P z).1-
              normalTransport c (g w) h (V w) (P z).1))).2|≤Cr*h^4*r^4 ∧
          (P z).1.2=z.2 ∧
          ((buf w).χ₀ z=0 → P z=time z) ∧
          (∀ ambient : State→State, ambient (z,Sf w z)=time z →
            commonMap ambient (anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK ambient))
                (z,Sf w z)=P z) ∧
          ((buf w).χ₀ z≠0 → branch (oriented (F.atParam θ) w)
            (vector J (r^2) (r^2*z.2)) U'.stageRegion w.sign h (chartInput φ (r^2) (Sf w z) z)
            (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) (Sf w z) z))) ∧
        (∀ z∈(buf w).core, P z=RK (z,Sf w z)) ∧
        ∀ L∈Icc U'.Llo U'.Lhi,
          let x := outerCollarEnd U.δ w
          x∈collarFirstEntry U' w r h ∧ P (x,L)=RK ((x,L),Sf w (x,L))


set_option maxHeartbeats 5000000 in
/-- On the same step-independent real reference selected by R08,
solve the continuous normal equation with its actual normalized
cubic source. The exact characteristic resolvent cancels that
leading reference residual at the numerical output points. The
physical output still uses the original d-stage branch. -/
theorem theorem_a_ii_common_normal_resolvent {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualCommonNormalResolvent (ρ:=ρ) F := by
  classical
  unfold ActualCommonNormalResolvent
  have parent := theorem_a_ii_common_reference_defect hΩ F
  unfold ActualCommonReferenceDefect at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C,Cp,K,K1,U,φ,d,dp,old,m,mp,ms,buf,
    valid,valid',crit,region,graph,lo,hi,curve,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have K0 := zero_le_one.trans K1
  have Kp := zero_lt_one.trans_le K1
  have δp := valid.1
  let γ := min old.κ (7*U.δ/8)/2
  have γp : 0<γ := half_pos (lt_min old.κ_pos (by linarith only [δp]))
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp M M1 Mc Mc1 cb using coeff
  have small (w : Wing) : 5*(η w*M w)≤γ/4 := (cb w).2.1
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let MM := max (M .attracting) (M .repelling)
  let MC := max (Mc .attracting) (Mc .repelling)
  have MM1 : 1≤MM := (M1 _).trans (le_max_left ..)
  have MC1 : 1≤MC := (Mc1 _).trans (le_max_left ..)
  have Mle (w : Wing) : M w≤MM := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have MCle (w : Wing) : Mc w≤MC := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let Mb := γ/20
  have Mb0 : 0≤Mb := by positivity
  -- All physical source coefficients and comparison-field bounds are
  -- chosen before r and θ. The larger ball is not used in the map.
  let W := |U.Llo|+|U.Lhi|+1
  have W0 : 0≤W := by dsimp [W]; positivity
  have det (L : ℝ) (h : L∈Icc (U.Llo-1) (U.Lhi+1)) : |L|≤W := by
    exact abs_le.mpr ⟨by dsimp [W]; linarith only [h.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [h.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  let X := 3*U.δ
  have X0 : 0≤X := by positivity
  let D := max d (2*(1+X+X^2+old.strip))
  have dD : d≤D := le_max_left ..
  have Dp : 0<D := dp.trans_le dD
  have strip0 := zero_le_one.trans old.strip_one
  obtain ⟨Kf,Kf1,kjet⟩ := canonical_uniform_physical_jets (ρ:=ρ) D W W0
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Kfp := zero_lt_one.trans_le Kf1
  have Btp := zero_lt_one.trans_le Bt1
  let α := Bt^3+1
  have α0 : 0≤α := by positivity
  have jr (w : Wing) := uniform_common_cubic_source (buf w) Bp.le α0
  choose Mr Mr0 jrBound using jr
  let MR := max (Mr .attracting) (Mr .repelling)
  have MR0 : 0≤MR := (Mr0 _).trans (le_max_left ..)
  have Mrle (w : Wing) : Mr w≤MR := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let R' := min R (min 1 η₀)
  have R'p := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min 1 (min (min m (1/32:ℝ)/(2*K))
    (min (1/(4*Bt*Kf)) (min (D/(8*Bt*Kf)) (min (1/(2*Kf)) (U.δ/(4*Bt*Kf)))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one
    (lt_min (div_pos (lt_min mp (by norm_num)) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have faces : H'≤H ∧ H'≤1 ∧ H'≤min m (1/32:ℝ)/(2*K) ∧
      H'≤1/(4*Bt*Kf) ∧ H'≤D/(8*Bt*Kf) ∧ H'≤1/(2*Kf) ∧ H'≤U.δ/(4*Bt*Kf) := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  have move : 2*H'*K≤min m (1/32:ℝ) := by
    have a := (le_div_iff₀ (by positivity : 0<2*K)).mp faces.2.2.1
    nlinarith only [a]
  have smallSt : 2*H'*Bt*Kf≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp faces.2.2.2.1
    nlinarith only [a]
  have stay : 2*H'*Bt*Kf≤D/4 := by
    have a := (le_div_iff₀ (by positivity : 0<8*Bt*Kf)).mp faces.2.2.2.2.1
    nlinarith only [a]
  have flSmall : H'*Kf≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<2*Kf)).mp faces.2.2.2.2.2.1
    nlinarith only [a]
  have outRoom : H'*Bt*Kf≤U.δ/4 := by
    have a := (le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp faces.2.2.2.2.2.2
    nlinarith only [a]
  let E := cubicDefectBound Kf Bt H' (old.strip+3*U.δ+W) (old.strip*(B+1))
  have E0 : 0≤E := zero_le_one.trans (le_max_left ..)
  let Ftr := Bt*Kf
  have Ft0 : 0≤Ftr := by positivity
  let A := sourceRemainderBudget E B (3*U.δ) K Ftr C
  have A0 : 0≤A := by unfold A sourceRemainderBudget; positivity
  let Cr := 1+A+MR*(K+C)+MR*(K+MC)
  have Crp : 0<Cr := by positivity
  refine ⟨R',R'p,H',H'p,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C,Cp,K,K1,U,φ,d,dp,old,m,mp,ms,buf,
    γ,γp,Mb,Mb0,MC,MC1,MM,MM1,MR,MR0,Cr,Crp,valid,valid',crit,region,graph,lo,hi,curve,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨sq_nonneg r,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (ηle w))))⟩
  have room (x v : ℝ) (hx : |x|≤2*U.δ+3*m) (hv : |v|≤old.strip) :
      ‖((x,x^2+r^2*v):Plane)‖≤D/2 := by
    have xbd : |x|≤X := by dsimp [X]; linarith only [hx,ms,δp]
    have x2bd : x^2≤X^2 := by
      rw [←sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) xbd 2
    have b := (le_max_right d (2*(1+X+X^2+old.strip)) : 2*(1+X+X^2+old.strip)≤D)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    refine ⟨xbd.trans (by linarith only [X0,sq_nonneg X,strip0,b]),?_⟩
    have a := abs_add_le (x^2) (r^2*v)
    rw [abs_of_nonneg (sq_nonneg x),abs_mul,abs_of_nonneg (sq_nonneg r)] at a
    have vr := (mul_le_mul ν1 hv (abs_nonneg _) zero_le_one)
    linarith only [a,x2bd,vr,X0,b]
  obtain ⟨Sf,f,g,hflow,henh,refs,maps⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have times (w : Wing) := reference_paths_shrink faces.1 (refs w).2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :
      z.1-r^2*z.2+2*z.1*Sf w z+r^2*Sf w z*axisPartial (1,0) (Sf w) z=0 :=
    canonical_reference_buffer_tangent valid rp curve (ref w)
      ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have bj (w : Wing) : boundedJointJet 5 Mb (completedBaseSpeed w (r^2) (buf w).χ₁ (Sf w)) := by
    refine jet_mono' (cs w).1 le_rfl ?_
    have e := mul_le_mul_of_nonneg_right (hn w).2 (zero_le_one.trans (M1 w))
    dsimp [Mb]
    linarith only [e,small w]
  have cj (w : Wing) : boundedJointJet 5 MC (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) :=
    jet_mono' (cs w).2.1 le_rfl (MCle w)
  have normal (w : Wing) : NormalResolventData w (r^2) old.κ H' K γ Mb MC (buf w).χ₁ (Sf w) (g w) :=
    normal_resolvent_data H'p K0 γp Mb0 (zero_le_one.trans MC1) (by dsimp [Mb]; linarith only [γp])
      (tangent w) (times w) (bj w) (cj w) (cs w).2.2
  refine ⟨Sf,f,g,hflow,henh,?_,?_⟩
  · intro w
    exact ⟨(refs w).1,(refs w).2.1,ref w,times w,
      jet_mono' (cs w).1 le_rfl (mul_le_mul_of_nonneg_left (Mle w) (sq_nonneg r)),
      normal w,(refs w).2.2.2.2.1,(refs w).2.2.2.2.2⟩
  intro θ
  let T := F.atParam θ
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,ea,eb,ca,cb'⟩ := tables θ
  have ord (w : Wing) : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have row (w : Wing) : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt (w : Wing) : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ca' (w : Wing) : |Cubic.alpha (oriented T w)|≤α := by
    cases w
    · exact ca
    · change |Cubic.alpha (inverseTable (F.atParam θ))|≤α
      rw [ea]; exact ca
  have cb'' (w : Wing) : |Cubic.beta (oriented T w)|≤α := by
    cases w
    · exact cb'
    · change |Cubic.beta (inverseTable (F.atParam θ))|≤α
      rw [eb]; exact cb'
  let R3 := fun w => commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
  let c := fun w => completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
  have source (w : Wing) : boundedJointJet 5 MR (R3 w) :=
    jet_mono' (jrBound w (r^2) ⟨sq_nonneg r,ν1⟩ _ _ (ca' w) (cb'' w) _ (ref w).joint) le_rfl (Mrle w)
  have solved (w : Wing) := (normal w).solve MR MR0 (R3 w) (source w)
  choose V vj law unique quad using solved
  refine ⟨V,fun w=>⟨source w,vj w,law w,quad w⟩,?_⟩
  intro h hh w
  have hhH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans faces.1⟩
  have h1 : h≤1 := hh.2.trans faces.2.1
  have ht : h∈Icc (-2*H') (2*H') := ⟨by linarith only [hh.1,H'p],by linarith only [hh.2,H'p]⟩
  have actual (h : ℝ) (hh : h∈Ioc 0 H') (z : Plane) (nz : (buf w).χ₀ z≠0) :
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*z.2)) (ball 0 d)
        w.sign h (chartInput φ (r^2) (Sf w z) z)
          (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) (Sf w z) z) := by
    rw [←region]
    exact ((maps θ h ⟨hh.1,hh.2.trans faces.1⟩ w).1 z).2.2.2.2.2.2 nz
  have phys := canonical_reference_physical_expansion (ρ:=ρ) (T:=T) valid ms rp r1 H'p Dp dD K0
    Kf1 Bt1 strip0 Bp.le W0 curve room (kjet (r^2) ⟨sq_nonneg r,ν1⟩) det
    (ref w).joint (ref w).strip (tangent w) (times w) move smallSt stay flSmall outRoom
    (ord w) (row w) (wt w) actual h hh
  have mapsH := maps θ h hhH w
  let P := referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
  let Inc := referenceIncrement T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
  have cbound := common_reference_residual_expansion (T:=T) valid ms rp r1 K0 Bp.le Cp.le E0 Ft0
    curve (ref w).joint (times w) hh h1 (fun z=>(mapsH.1 z).1) (fun z nz=>by
      obtain ⟨p,a,b,c⟩ := phys z nz
      exact ⟨p,a.trans_eq (by dsimp [Ftr]; ring),b,c⟩)
  have srLip := (bounded_slope (by decide : (1:ℕ)≤5) (source w)).2
  refine ⟨?_,mapsH.2.1,?_⟩
  · intro z
    obtain ⟨ib,inorm,pnorm,detune,ext,anchor,br⟩ := mapsH.1 z
    have tr : ‖g w z h-z‖≤K*h := by simpa [abs_of_pos hh.1] using (times w).travel z h ht
    have dif : ‖(P z).1-g w z h‖≤C*h^3*(r^2)^2 := by
      change ‖g w z h+(Inc z).1-g w z h‖≤_
      rw [add_sub_cancel_left,show (r^2)^2=r^4 by ring]
      exact ib
    have atOut := reference_output_cubic_readback (Sf:=Sf w) (R3:=R3 w) (P:=P z) (z:=z)
      (sq_nonneg r) ν1 hh.1 h1 Cp.le MR0 tr dif (cbound z) srLip
    have atOut' : |(P z).2-Sf w (P z).1-h^3*r^2*R3 w (P z).1|≤Cr*h^4*r^2 :=
      atOut.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [Cr]; linarith only [mul_nonneg MR0 (show 0≤K+MC by positivity)]) (by positivity)) (sq_nonneg r))
    have q := (quad w h ⟨hh.1.le,hh.2⟩ (P z).1).2
    let δ := V w (P z).1-normalTransport (c w) (g w) h (V w) (P z).1
    have term : |r^2*h^2*(h*R3 w (P z).1-δ)|≤MR*(K+MC)*h^4*r^2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤r^2*h^2),abs_sub_comm]
      have e : |δ-h*R3 w (P z).1|≤MR*(K+MC)*h^2 := q
      exact (mul_le_mul_of_nonneg_left e (by positivity : 0≤r^2*h^2)).trans_eq (by ring)
    have corrected : |(P z).2-Sf w (P z).1-r^2*h^2*δ|≤Cr*h^4*r^2 := by
      rw [show (P z).2-Sf w (P z).1-r^2*h^2*δ=
        ((P z).2-Sf w (P z).1-h^3*r^2*R3 w (P z).1)+r^2*h^2*(h*R3 w (P z).1-δ) by ring]
      refine (abs_add_le ..).trans ((add_le_add atOut term).trans ?_)
      dsimp [Cr]
      have e := mul_nonneg (show 0≤h^4 by positivity) (sq_nonneg r)
      nlinarith only [e]
    have rawPhys := physical_normal_residual_readback φ (x:=(P z).1.1) (d:=0) (sq_nonneg r) (by
      simpa only [sub_zero] using pnorm)
    rw [add_zero] at rawPhys
    have corrPhys := physical_normal_residual_readback φ (x:=(P z).1.1) (sq_nonneg r) corrected
    refine ⟨ib,inorm,pnorm,atOut',corrected,rawPhys.trans_eq (by ring),corrPhys.trans_eq (by ring),
      detune,ext,anchor,br⟩
  · intro L hl
    exact mapsH.2.2 L hl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
