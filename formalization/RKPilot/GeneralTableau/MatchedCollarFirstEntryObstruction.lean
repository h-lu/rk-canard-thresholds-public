module
public import RKPilot.GeneralTableau.MatchedCollarActualFirstResponse

/-! The old selected cutoff completion has a nonzero first response
at the actual physical first-entry endpoint on both wings. The
selection, charts, phase arcs, and real flow are retained from R06.
The radius is shrunk once before selecting a step; the response
limit itself is at fixed positive radius and tableau. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
  EnhancedFlow OverlapOrbit ActualDetuningReadback
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem response_endpoint_mem_firstEntry {U : Uniform} (valid : U.valid)
    {r h : ℝ} (hp : 0<h) (w : Wing) :
    outerCollarEnd U.δ w∈collarFirstEntry U w r h := by
  refine ⟨?_,?_⟩
  · cases w <;> simp only [outerCollarEnd,collar,mem_Icc] <;> constructor <;> linarith only [valid.1]
  · unfold collarOuterDist
    rw [sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith only [valid.2.2.2.2.1]) hp.le) (sq_nonneg r)

/-- The response trace is an obstruction to every step-independent
quadratic physical correction, even if its radius dependence is
unbounded. The h-window is permitted to depend on the fixed radius
and correction value. -/
theorem positive_trace_excludes_quadratic_correction {r H η : ℝ}
    (_rp : 0<r) (Hp : 0<H) (ηp : 0<η)
    {c : Wing→ℝ} {err : Ioc (0:ℝ) H→Wing→ℝ}
    (cp : ∀ w, 0<c w)
    (linear : ∀ h : Ioc (0:ℝ) H, (h:ℝ)≤η → ∀ w, c w*(h:ℝ)≤err h w) :
    ∀ correction : Wing→ℝ, ∀ D≥(0:ℝ), ∀ ε>0, ∃ h : Ioc (0:ℝ) H,
      (h:ℝ)≤ε ∧ ∀ w, D*(h:ℝ)^3*r^4 <
        |err h w-(h:ℝ)^2*r^4*correction w| := by
  intro correction D D0 ε ep
  let a := min (c .attracting) (c .repelling)
  have ap : 0<a := lt_min (cp _) (cp _)
  have ale (w : Wing) : a≤c w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let M := r^4*(|correction .attracting|+|correction .repelling|+D)+1
  have Mp : 0<M := by unfold M; positivity
  let t := min H (min η (min ε (min 1 (a/(2*M)))))
  have tp : 0<t := lt_min Hp (lt_min ηp (lt_min ep
    (lt_min zero_lt_one (div_pos ap (by positivity)))))
  have faces : t≤H ∧ t≤η ∧ t≤ε ∧ t≤1 ∧ t≤a/(2*M) := by
    have b : t≤t := le_rfl
    simpa only [t,le_min_iff] using b
  let h : Ioc (0:ℝ) H := ⟨t,tp,faces.1⟩
  refine ⟨h,faces.2.2.1,fun w => ?_⟩
  have l := linear h faces.2.1 w
  change c w*t≤err h w at l
  have br : |correction w|+D≤|correction .attracting|+|correction .repelling|+D := by
    cases w <;> linarith only [abs_nonneg (correction .attracting),abs_nonneg (correction .repelling)]
  have leM : r^4*(|correction w|+D)≤M := by
    dsimp [M]
    linarith only [mul_le_mul_of_nonneg_left br (by positivity : 0≤r^4)]
  have tw : t*M≤a/2 := by
    have b := (le_div_iff₀ (by positivity : 0<2*M)).mp faces.2.2.2.2
    linarith only [b]
  have t2 : t^2≤t := by nlinarith only [mul_le_mul_of_nonneg_right faces.2.2.2.1 tp.le]
  have cost : D*t^3*r^4+t^2*r^4*|correction w|≤a*t/2 := by
    have b := mul_le_mul_of_nonneg_left leM tp.le
    have m : t*r^4*(|correction w|+D)≤a/2 := by nlinarith only [tw,b]
    have q := mul_le_mul_of_nonneg_right t2 (by positivity : 0≤D*r^4*t)
    nlinarith only [mul_le_mul_of_nonneg_right m tp.le,q]
  have cc : a*t≤err h w := (mul_le_mul_of_nonneg_right (ale w) tp.le).trans l
  have low := le_abs_self (err h w-t^2*r^4*correction w)
  have e := mul_le_mul_of_nonneg_left (le_abs_self (correction w)) (by positivity : 0≤t^2*r^4)
  change D*t^3*r^4 < |err h w-t^2*r^4*correction w|
  nlinarith only [cost,cc,low,e,mul_pos ap tp]

/-- Explicit, reducible statement of the retained map family and its
first response at the actual physical outer endpoints. -/
def ActualFirstEntryResponse {ρ : Radii} (F : Family) : Prop :=
    let J := canonicalDatum ρ
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B_pair > (0:ℝ),
      ∃ B_enh > (0:ℝ), ∃ ℓ_enh > (0:ℝ),
      ∃ A ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ W ≥ (1:ℝ),
      ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ Q_seed ≥ (1:ℝ), ∃ ℓ > (0:ℝ),
      ∃ B > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ P ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d > (0:ℝ),
      ∃ completion : TransitionCompletion U,
      let U' := bridgeAdmissionGeometry U (P+max B D)
      U.valid ∧ U'.valid ∧ critical J U' φ ∧
      U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
      U'.driftLo=1/16 ∧ U'.driftHi=3 ∧ (0:ℝ)∈Icc U'.Llo U'.Lhi ∧
      (∀ t, |t|≤3*U.δ → φ t=t^2) ∧
      ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection) (V : Wing→Plane→ℝ)
          (B_V : Wing→ℝ),
        flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
        (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
          f.m w=(fun x L => φ x+r^2*Sf w (x,L))) ∧
        (∀ w, TransitionReferenceWing F J φ U w d r B completion (Sf w) ∧
          (∀ z, completion.χ w z=0 → Sf w z=0) ∧
          0≤B_V w ∧ boundedJointJet 4 (B_V w) (V w) ∧
          (∀ z, responseBase w (r^2) (completion.χ w) (Sf w) z*axisPartial (1,0) (V w) z+
            responseDamping w (r^2) completion.κ (completion.χ w) (Sf w) z*V w z=
              responseForcing w (r^2) (completion.χ w) (Sf w) z) ∧
          0<V w (outerCollarEnd U.δ w,0)) ∧
        ∀ θ : F.Param,
          ∃ (S : Ioc (0:ℝ) H → Wing→Plane→ℝ)
            (e : Ioc (0:ℝ) H → Wing→Plane≃ₜ Plane)
            (a : Ioc (0:ℝ) H → Wing→ℝ→ℝ)
            (N : Ioc (0:ℝ) H → Wing→ℝ→ℕ)
            (y : Ioc (0:ℝ) H → Wing→ℝ→ℝ),
          let T := F.atParam θ
          let m := fun h : Ioc (0:ℝ) H => gluedSelection T J φ U d r (h:ℝ) (S h) (a h) (N h)
          (∀ h : Ioc (0:ℝ) H, mapOK U' φ J T r (h:ℝ) (m h) ∧
            (∀ w, HighBridgeSeed T J φ U w d r (h:ℝ) A E M W C K Q_seed ℓ B
                (S h w) (e h w) (a h w) (N h w) (y h w) ∧
              (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N h w L+1, ∀ t∈Icc (3*U.δ/4) (a h w L),
                let p := point T J φ w d r (h:ℝ) (S h w) i (t,L)
                p=(p.1,(m h).paste U.δ w p.1 L)) ∧
              (∀ L∈Icc U.Llo U.Lhi, (m h).u w 0 L=y h w L) ∧
              ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a h w L), ∀ i≤N h w L+1,
                let q := scaledPhase T J φ w d r (h:ℝ) (S h w) i
                ∃ ch : TargetChart q (t,L), ContDiffAt ℝ 7 ch.phase (target q (t,L)) ∧
                  ContDiffAt ℝ 7 ch.height (target q (t,L)) ∧
                  ∀ k≤7, ‖iteratedFDeriv ℝ k ch.height (target q (t,L))‖≤D) ∧
            (∀ w, TransitionCollar T J φ U w d r (h:ℝ) ℓ completion (S h w) (e h w)) ∧
            (∀ w z, |S h w z-Sf w z|≤B_pair*(h:ℝ))) ∧
          (∀ ε>0, ∃ Hε>0, ∀ h : Ioc (0:ℝ) H, (h:ℝ)≤Hε → ∀ w x,
            |(S h w (x,0)-Sf w (x,0))/(h:ℝ)-V w (x,0)|≤ε) ∧
          (∃ H₁>0, ∀ h : Ioc (0:ℝ) H, (h:ℝ)≤H₁ → ∀ w,
            let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r (h:ℝ) ∧
            r^2*V w (x,0)/2*(h:ℝ)≤(m h).m w x 0-f.m w x 0) ∧
          (∀ collarJet : Wing→Graph, ∀ D₀≥(0:ℝ), ∀ ε>0,
            ∃ h : Ioc (0:ℝ) H, (h:ℝ)≤ε ∧ ∀ w,
              D₀*(h:ℝ)^3*r^4 < |collarError f (m h) collarJet r (h:ℝ) w (outerCollarEnd U.δ w) 0|)

set_option maxHeartbeats 4000000 in
/-- On the original admitted R06 map family, at every sufficiently
small *fixed positive* radius, the divided-height first step response
exists uniformly on the L=0 slice, is independent of the tableau,
and is strictly positive at the fixed physical first-entry section
of each wing. In physical height the discrepancy is therefore
linear in the step at each such radius. The old completion cannot
supply the matched cubic anchor bound by a step-independent
quadratic correction.

This is an obstruction to this completion and selection, not a
statement that all mapOK witnesses or StatementA are false. -/
theorem theorem_a_ii_actual_first_entry_linear_response {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualFirstEntryResponse (ρ:=ρ) F := by
  unfold ActualFirstEntryResponse
  classical
  let J := canonicalDatum ρ
  obtain ⟨R,Rp,H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,
    B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,U,φ,d,dp,P,P1,completion,x,valid,valid',region,graph,lo,hi,
    crit,hl,curve,dom,win,point,select⟩ := theorem_a_ii_actual_cutoff_quadratic_obstruction hΩ F
  let U' := bridgeAdmissionGeometry U (P+max B D)
  have hL : (0:ℝ)∈Icc U.Llo U.Lhi := hl
  have room₀ : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have inC : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith only [valid.1],le_rfl⟩
    have q := (crit.2.2 _ inC).2
    rw [graph,curve _ (by rw [abs_of_pos (by linarith only [valid.1] : 0<2*U.δ)]; linarith only [valid.1]),
      mem_ball,dist_zero_right] at q
    exact q
  have A0 := zero_le_one.trans completion.strip_one
  let κ₀ := min completion.κ (7*U.δ/8)/2
  have κ₀p : 0<κ₀ := half_pos (lt_min completion.κ_pos (by linarith only [valid.1]))
  let cost := completion.strip^2*B+completion.κ*completion.strip*B+1
  have costp : 0<cost := by dsimp [cost]; have := completion.κ_pos; positivity
  have transport_window (w : Wing) : ∃ η>0, ∀ ν, 0<ν → ν≤η → ∀ Sf : Plane→ℝ,
      boundedJointJet 6 B Sf → ∃ V : Plane→ℝ, ∃ C≥(0:ℝ), boundedJointJet 4 C V ∧
        ∀ z, responseBase w ν (completion.χ w) Sf z*axisPartial (1,0) V z+
          responseDamping w ν completion.κ (completion.χ w) Sf z*V z=
            responseForcing w ν (completion.χ w) Sf z := by
    obtain ⟨η,ep,sol⟩ := canonical_response_transport valid (completion.cut w) completion.κ_pos Bp.le
    exact ⟨η,ep,fun ν νp small Sf sj => sol νp small sj⟩
  choose η ηp transport using transport_window
  let R' := min R (min 1 (min (η .attracting) (min (η .repelling)
    (min (κ₀/(B+1)) (min (completion.κ*U.δ/cost) (d/(8*(completion.strip+1))))))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min (ηp _) (lt_min (ηp _)
    (lt_min (div_pos κ₀p (by positivity))
      (lt_min (div_pos (mul_pos completion.κ_pos valid.1) costp) (div_pos dp (by positivity)))))))
  have shrink : R'≤R ∧ R'≤1 ∧ R'≤η .attracting ∧ R'≤η .repelling ∧
      R'≤κ₀/(B+1) ∧ R'≤completion.κ*U.δ/cost ∧ R'≤d/(8*(completion.strip+1)) := by
    have a : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using a
  refine ⟨R',R'p,H,Hp,Bpair,Bpairp,Benh,Benhp,ℓenh,ℓenhp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,
    B,Bp,D,D1,P,P1,U,φ,d,dp,completion,valid,valid',crit,region,graph,lo,hi,hl,curve,?_⟩
  intro r hr
  have rp := hr.1
  have rone : r≤1 := hr.2.trans shrink.2.1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right rone rp.le]
  have νone : r^2≤1 := νr.trans rone
  have shr : r^2≤R' := νr.trans hr.2
  have small₁ : r^2*B≤κ₀ := by
    have b := (le_div_iff₀ (by positivity : 0<B+1)).mp (shr.trans shrink.2.2.2.2.1)
    nlinarith only [b,sq_nonneg r]
  have small₂ : (r^2)^2*completion.strip^2*B+completion.κ*r^2*completion.strip*B≤completion.κ*U.δ := by
    have b := (le_div_iff₀ costp).mp (shr.trans shrink.2.2.2.2.2.1)
    have q : (r^2)^2≤r^2 := by nlinarith only [mul_le_mul_of_nonneg_left νone (sq_nonneg r)]
    have q' := mul_le_mul_of_nonneg_right q (show 0≤completion.strip^2*B by positivity)
    dsimp [cost] at b
    nlinarith only [b,q',sq_nonneg r]
  have roomSmall : r^2*(completion.strip+1)≤d/8 := by
    have b := (le_div_iff₀ (by positivity : 0<8*(completion.strip+1))).mp
      (shr.trans shrink.2.2.2.2.2.2)
    linarith only [b]
  have room := canonical_response_chart_room valid.1 (sq_pos_of_pos rp) room₀ curve roomSmall
  obtain ⟨Sf,f,hflow,henh,data,ref,lower,maps,roots⟩ := select r ⟨rp,hr.2.trans shrink.1⟩
  let i : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i,Classical.choice (F.nonempty i)⟩
  obtain ⟨Hθ₀,Hθ₀p,Hθ₀H,maps₀⟩ := maps θ₀
  have exterior (w : Wing) : ∀ z, completion.χ w z=0 → Sf w z=0 := by
    apply transition_reference_exterior_zero (T:=F.atParam θ₀) (J:=J) (φ:=φ)
      (r:=r) (d:=d) (ℓ:=ℓ) (B:=Bpair) Hp
    intro h hh
    obtain ⟨S,e,a,N,y,hm,seed,pair,charts⟩ := maps₀ h hh
    obtain ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,act,first,_⟩ := charts w
    exact ⟨S w,e w,⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,act,first⟩,pair w⟩
  have tangent (w : Wing) := response_tangent_law valid rp curve (ref w) (exterior w)
  have responses (w : Wing) : ∃ V : Plane→ℝ, ∃ C≥(0:ℝ), boundedJointJet 4 C V ∧
      ∀ z, responseBase w (r^2) (completion.χ w) (Sf w) z*axisPartial (1,0) V z+
        responseDamping w (r^2) completion.κ (completion.χ w) (Sf w) z*V z=
          responseForcing w (r^2) (completion.χ w) (Sf w) z :=
    transport w (r^2) (sq_pos_of_pos rp)
      (shr.trans (show R'≤η w by cases w <;> first | exact shrink.2.2.1 | exact shrink.2.2.2.1)) (Sf w) (ref w).joint
  choose V B_V BV0 Vreg pde using responses
  have positive (w : Wing) : 0<V w (outerCollarEnd U.δ w,0) :=
    physical_outer_response_positive valid (completion.cut w) hL completion.κ_pos (sq_pos_of_pos rp)
      A0 Bp.le (ref w).joint (ref w).strip ((Vreg w).1.differentiable (by decide))
      small₁ small₂ (tangent w) (pde w)
  refine ⟨Sf,f,V,B_V,hflow,henh,data,
    (fun w => ⟨ref w,exterior w,BV0 w,Vreg w,pde w,positive w⟩),?_⟩
  intro θ
  obtain ⟨Hθ,Hθp,HθH,chooseMap⟩ := maps θ
  choose S e a N y cert using fun h : Ioc (0:ℝ) H => chooseMap h.val h.property
  let T := F.atParam θ
  let m := fun h : Ioc (0:ℝ) H => gluedSelection T J φ U d r (h:ℝ) (S h) (a h) (N h)
  have actual (h : Ioc (0:ℝ) H) (w : Wing) :
      TransitionCollar T J φ U w d r (h:ℝ) ℓ completion (S h w) (e h w) := by
    obtain ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,act,first,_⟩ := (cert h).2.2.2 w
    exact ⟨C₀,M₀,B₀,B₂,Q₀,E₀,P₀,D₀,act,first⟩
  have convergence : ∀ ε>0, ∃ Hε>0, ∀ h : Ioc (0:ℝ) H, (h:ℝ)≤Hε → ∀ w x,
      |(S h w (x,0)-Sf w (x,0))/(h:ℝ)-V w (x,0)|≤ε := by
    intro ε ep
    have windows (w : Wing) := canonical_actual_first_response (ρ:=ρ) (T:=T) (ℓ:=ℓ) valid rp (BV0 w)
      (F.order θ.1 θ.2) curve room (ref w).joint (Vreg w) (ref w).strip (exterior w) (tangent w) (pde w) ε ep
    choose Hw Hwp limits using windows
    let Hε := min (Hw .attracting) (Hw .repelling)
    refine ⟨Hε,lt_min (Hwp _) (Hwp _),fun h hh w x => ?_⟩
    have hle : (h:ℝ)≤Hw w := hh.trans (by cases w <;> first | exact min_le_left .. | exact min_le_right ..)
    exact limits w h ⟨h.property.1,hle⟩ (S h w) (e h w) (actual h w) x
  let trace := fun w => V w (outerCollarEnd U.δ w,0)
  let ε₀ := min (trace .attracting) (trace .repelling)/2
  have ε₀p : 0<ε₀ := half_pos (lt_min (positive _) (positive _))
  have εle (w : Wing) : ε₀≤trace w/2 := by
    unfold ε₀
    gcongr
    cases w <;> first | exact min_le_left .. | exact min_le_right ..
  obtain ⟨H₁,H₁p,near⟩ := convergence ε₀ ε₀p
  have linear (h : Ioc (0:ℝ) H) (hh : (h:ℝ)≤H₁) (w : Wing) :
      r^2*trace w/2*(h:ℝ)≤(m h).m w (outerCollarEnd U.δ w) 0-f.m w (outerCollarEnd U.δ w) 0 := by
    let z := outerCollarEnd U.δ w
    have b := abs_le.mp (near h hh w z)
    have lower : trace w/2≤(S h w (z,0)-Sf w (z,0))/(h:ℝ) := by
      have b' : -ε₀≤(S h w (z,0)-Sf w (z,0))/(h:ℝ)-trace w := b.1
      linarith only [b',εle w]
    have lm := (le_div_iff₀ h.property.1).mp lower
    have bm := mul_le_mul_of_nonneg_left lm (sq_nonneg r)
    rw [(data w).2]
    change r^2*trace w/2*(h:ℝ)≤φ z+r^2*S h w (z,0)-(φ z+r^2*Sf w (z,0))
    nlinarith only [bm]
  refine ⟨S,e,a,N,y,(fun h => ⟨(cert h).1,(cert h).2.1,actual h,(cert h).2.2.1⟩),
    convergence,⟨H₁,H₁p,fun h hh w => ⟨response_endpoint_mem_firstEntry valid' h.property.1 w,linear h hh w⟩⟩,?_⟩
  intro collarJet D₀ D0 ε ep
  have p (w : Wing) : 0<r^2*trace w/2 := half_pos (mul_pos (sq_pos_of_pos rp) (positive w))
  obtain ⟨h,hh,violate⟩ := positive_trace_excludes_quadratic_correction rp Hp H₁p p linear
    (fun w => collarJet w (outerCollarEnd U.δ w) 0) D₀ D0 ε ep
  exact ⟨h,hh,violate⟩

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
