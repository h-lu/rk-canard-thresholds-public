module
public import RKPilot.GeneralTableau.MatchedCommonC1FixedPoint
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R14: existence and C¹ regularity of the invariant graph of the
actual R13 common numerical map. All R13 clauses are retained;
only the uniform radius and step faces are reduced. At the fixed
physical first-entry points the new graph obeys the physical RK
map and the uncorrected O(h² r⁴) height estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientC1FixedGraph {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4

set_option maxHeartbeats 5200000 in
/-- On both actual numerical wings, the same completed map of R13
has a C¹ fixed graph in the original relative first-jet cone.
Existence, regularity, and entry readback are all for this graph,
with no change of physical branch or geometry. -/
theorem theorem_a_ii_ambient_c1_fixed_graph {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientC1FixedGraph (ρ:=ρ) F := by
  classical
  unfold ActualAmbientC1FixedGraph
  have parent := theorem_a_ii_ambient_first_jet_cone hΩ F
  unfold ActualAmbientFirstJetCone at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let lam := min old.κ (7*U.δ/8)
  have δp := valid.1
  have lamp : 0<lam := lt_min old.κ_pos (by positivity)
  let M := old.κ+5*U.δ
  have Mp : 0<M := add_pos old.κ_pos (by positivity)
  let L := B+1
  have L1 : 1≤L := by dsimp [L]; linarith
  let ℓ := 1+L+4*D/lam
  have Lℓ : L≤ℓ := by dsimp [ℓ]; linarith only [div_nonneg (show 0≤4*D by positivity) lamp.le]
  have ℓp : 0<ℓ := zero_lt_one.trans_le (L1.trans Lℓ)
  have slopeBudget : D≤lam*ℓ/4 := by
    have e : lam*(4*D/lam)=4*D := by field_simp
    dsimp [ℓ]
    nlinarith only [e,lamp.le,mul_nonneg lamp.le (zero_le_one.trans L1)]
  let R' := min R (min 1 (lam/(16*D*(1+ℓ))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (by positivity))
  let H' := min H (min 1 (min (1/lam) (min (1/M) (lam/(4*(3*K^2+Cd))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H ∧ H'≤1 ∧ H'≤1/lam ∧ H'≤1/M ∧ H'≤lam/(4*(3*K^2+Cd)) := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  refine ⟨R',R'p,H',H'p,H₀,facesH.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    Av,Avp,Aj,Ajp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have radiusSmall : r^2*D*(1+ℓ)≤lam/16 := by
    have face : r≤lam/(16*D*(1+ℓ)) := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
    have e := (le_div_iff₀ (show 0<16*D*(1+ℓ) by positivity)).mp face
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right νr Dp.le) (show 0≤1+ℓ by positivity)
    nlinarith only [e,b]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  intro h hh w
  let RK := originalMap (F.atParam θ) (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans facesH.1⟩
  have hH₀ : h∈Ioc 0 H₀ := ⟨hp,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans facesH.2.1
  have timeLam : h*lam≤1 := (le_div_iff₀ lamp).mp (hh.2.trans facesH.2.2.1)
  have timeSmall : h*M≤1 := (le_div_iff₀ Mp).mp (hh.2.trans facesH.2.2.2.1)
  have gapTime : h*(3*K^2+Cd)≤lam/4 := by
    have e := (le_div_iff₀ (show 0<4*(3*K^2+Cd) by positivity)).mp (hh.2.trans facesH.2.2.2.2)
    nlinarith only [e]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry⟩ := maps h hH w
  let k := r^2*D*h
  let q := 1-lam*h/2
  have k0 : 0≤k := by positivity
  have q0 : 0≤q := rate.1
  have q1 : q<1 := rate.2
  have kBound : k*(1+ℓ)≤lam*h/16 := by
    have e := mul_le_mul_of_nonneg_right radiusSmall hp.le
    dsimp [k]
    nlinarith only [e]
  have klBound : ℓ*k≤lam*h/16 := by
    nlinarith only [kBound,k0]
  have kLBound : k*L≤lam*h/16 := (mul_le_mul_of_nonneg_left Lℓ k0).trans (by simpa only [mul_comm] using klBound)
  have small : k*L≤1/2 := by nlinarith only [kLBound,timeLam]
  have tcone : D*h+q*ℓ≤ℓ*(1-k*(1+ℓ)) := by
    have e := mul_le_mul_of_nonneg_right slopeBudget hp.le
    have b := mul_le_mul_of_nonneg_left kBound ℓp.le
    dsimp [q]
    nlinarith only [e,b,mul_nonneg (mul_nonneg lamp.le hp.le) ℓp.le]
  have tgap : q+k*(1+ℓ)+ℓ*k<1 := by
    dsimp [q]
    nlinarith only [kBound,klBound,mul_pos lamp hp]
  have dgap : q+ℓ*k<1-k*L := by
    dsimp [q]
    nlinarith only [klBound,kLBound,mul_pos lamp hp]
  have vert (p : State) (ps : p∈normalStrip (Sf w)) : |(verticalColumn P p).2|≤q := by
    have hv : |p.2|<old.strip+2 := by
      have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
      rw [sub_add_cancel] at b
      have s : |p.2-Sf w p.1|≤1 := ps
      linarith only [b,s,(ref w).strip p.1]
    have col := numerical_vertical_column_consistency (Hp.trans_le H₀H) ⟨hp.le,hH₀.2⟩
      (flow w).short (defect p ps).1 (mapjets p hv).2.1
    rw [ambient_vertical_column (ref w).joint (buf w).smooth₁ (satsame w) (tangent w) hv] at col
    let a := completedVerticalCoefficient w old.κ (buf w).χ₁ p.1
    have vc : -M≤a ∧ a≤-lam := completed_vertical_coefficient_bounds valid old (buf w) p.1
    have affine : 0≤1+h*a := by
      nlinarith only [mul_le_mul_of_nonneg_left vc.1 hp.le,timeSmall]
    have err : 3*K^2*h^2+Cd*h^3≤lam*h/4 := by
      have e := mul_le_mul_of_nonneg_right h1 (show 0≤Cd*h^2 by positivity)
      have g := mul_le_mul_of_nonneg_right gapTime hp.le
      nlinarith only [e,g]
    have e := abs_add_le ((verticalColumn P p).2-(1+h*a)) (1+h*a)
    rw [sub_add_cancel,abs_of_nonneg affine] at e
    have bd : |(verticalColumn P p).2-(1+h*a)|≤3*K^2*h^2+Cd*h^3 := col.1
    dsimp [q]
    nlinarith only [e,bd,err,mul_le_mul_of_nonneg_left vc.2 hp.le,mul_nonneg lamp.le hp.le]
  have reg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have new := numerical_closed_cone_fixed_graph_c1 (sq_nonneg r) hp.le Dp.le Bp.le Ajp.le q0 q1 small
    q0 Lℓ tcone tgap dgap reg (ref w).strip cone sec
    (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩) vert
  obtain ⟨S,σ,Sdata⟩ := new
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,?_⟩
  intro L' hL
  let x := outerCollarEnd U.δ w
  let p : State := ((x,L'),S (x,L'))
  have strip := Sdata.2.1.2.2.1 (x,L')
  have agree : P p=RK p := (entry L' hL).2 (S (x,L')) strip
  have fw := Sdata.2.2.2.2.2.2.2.1 (x,L')
  have fwRK : (RK p).2=S (RK p).1 := by rw [←agree]; exact fw
  have frozen : (RK p).1.2=L' := by rw [←agree]; exact (margins p strip).1
  have core := (physical_entry_in_core (r:=r) (h:=h) valid (buf w) (show L'∈Icc U.Llo U.Lhi from hL) hp).2
  have nz : (buf w).χ₀ p.1≠0 := by
    rw [(buf w).core_one _ core]
    norm_num
  have phys := (margins p strip).2.2.2.2.2 nz
  refine ⟨agree.symm,fwRK,frozen,phys.1,phys.2,?_,?_⟩
  · let out := chartOutput (oriented (F.atParam θ) w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) p.2 p.1
    change out=liftHeight φ (r^2) (RK p).1.1 (S (RK p).1)
    rw [←fwRK]
    apply Prod.ext
    · rfl
    · change out.2=φ out.1+r^2*((out.2-φ out.1)/r^2)
      field_simp
      ring
  · have refHeight : f.m w x L'=φ x+r^2*Sf w (x,L') :=
      congrFun (congrFun (refs w).2.1 x) L'
    rw [refHeight]
    change |(φ x+r^2*S (x,L'))-(φ x+r^2*Sf w (x,L'))|≤Av*h^2*r^4
    rw [show φ x+r^2*S (x,L')-(φ x+r^2*Sf w (x,L'))=r^2*(S (x,L')-Sf w (x,L')) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (Sdata.2.1.1 (x,L')) (sq_nonneg r)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
