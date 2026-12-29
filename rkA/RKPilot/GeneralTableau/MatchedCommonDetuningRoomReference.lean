module
public import RKPilot.GeneralTableau.MatchedCollarFirstEntryObstruction
import all RKPilot.GeneralTableau.MatchedCollarFirstEntryObstruction
public import RKPilot.GeneralTableau.MatchedCollarActualFirstResponse
public import RKPilot.GeneralTableau.MatchedCommonCompletionReference
import all RKPilot.GeneralTableau.MatchedCommonCompletionReference
public import RKPilot.GeneralTableau.MatchedCommonCompletionIncrement
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
public import RKPilot.GeneralTableau.MatchedCommonResolvedReference
import all RKPilot.GeneralTableau.MatchedCommonResolvedReference
public import RKPilot.GeneralTableau.MatchedCommonCubicResidual
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
public import RKPilot.GeneralTableau.MatchedCommonAmbientReference
import all RKPilot.GeneralTableau.MatchedCommonAmbientReference
public import RKPilot.GeneralTableau.MatchedCommonAmbientConsistency
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
public import RKPilot.GeneralTableau.MatchedCommonDerivativeDefect
import all RKPilot.GeneralTableau.MatchedCommonDerivativeDefect
public import RKPilot.GeneralTableau.MatchedCommonFixedTargetMultiplier
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
public import RKPilot.GeneralTableau.MatchedCommonSecantContraction
import all RKPilot.GeneralTableau.MatchedCommonSecantContraction
public import RKPilot.GeneralTableau.MatchedCommonNumericalSecant

/-! R40. Generated, exact proof-source replay of the named accepted
construction stages, with the original detuning-window field carried
through their existential tuples. No local analytic lemma is replaced.
See generate-matched-common-detuning-room.py for the complete transform. -/
@[expose] public section

namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Physical
noncomputable section

/-- The original strict canonical detuning window, with the
original radius and width witnesses retained. Subsequent radius
restrictions need not change this physical geometry or width. -/
def RetainedOriginalDetuningRoom (U : Uniform) : Prop :=
  ∃ R>0, ∃ CW>0, ∀ r∈Ioc 0 R, ∀ L, |L|≤CW*r → L∈Ioo U.Llo U.Lhi

theorem RetainedOriginalDetuningRoom.strict {U : Uniform}
    (room : RetainedOriginalDetuningRoom U) : (0:ℝ)∈Ioo U.Llo U.Lhi := by
  obtain ⟨R,Rp,CW,CWp,win⟩ := room
  exact win R ⟨Rp,le_rfl⟩ 0 (by simp [mul_nonneg CWp.le Rp.le])

theorem RetainedOriginalDetuningRoom.admitted {U : Uniform} (cap : ℝ)
    (room : RetainedOriginalDetuningRoom U) :
    RetainedOriginalDetuningRoom (AdmissionJets.bridgeAdmissionGeometry U cap) := room

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCollarFirstEntryObstruction. -/
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
  EnhancedFlow OverlapOrbit ActualDetuningReadback
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem response_endpoint_mem_firstEntry_with_room {U : Uniform} (valid : U.valid)
    {r h : ℝ} (hp : 0<h) (w : Wing) :
    outerCollarEnd U.δ w∈collarFirstEntry U w r h := by
  refine ⟨?_,?_⟩
  · cases w <;> simp only [outerCollarEnd,collar,mem_Icc] <;> constructor <;> linarith only [valid.1]
  · unfold collarOuterDist
    rw [sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith only [valid.2.2.2.2.1]) hp.le) (sq_nonneg r)

def ActualFirstEntryResponseWithRoom {ρ : Radii} (F : Family) : Prop :=
    let J := canonicalDatum ρ
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B_pair > (0:ℝ),
      ∃ B_enh > (0:ℝ), ∃ ℓ_enh > (0:ℝ),
      ∃ A ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ W ≥ (1:ℝ),
      ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ Q_seed ≥ (1:ℝ), ∃ ℓ > (0:ℝ),
      ∃ B > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ P ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d > (0:ℝ),
      ∃ completion : TransitionCompletion U,
      let U' := bridgeAdmissionGeometry U (P+max B D)
      RKPilot.SmallStep.CompactFold.CommonCompletion.RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
theorem theorem_a_ii_actual_first_entry_linear_response_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualFirstEntryResponseWithRoom (ρ:=ρ) F := by
  unfold ActualFirstEntryResponseWithRoom
  classical
  let J := canonicalDatum ρ
  obtain ⟨R,Rp,H,Hp,Pr,Prp,Qr,Qrp,κ,kp,c,cp,CW,CWp,A,A1,E,E1,M,Mp,W,W1,C,Cp,K,Kp,Q,Q1,ℓ,ℓp,
    B,Bp,Bpair,Bpairp,D,D1,Benh,Benhp,ℓenh,ℓenhp,U,φ,d,dp,P,P1,completion,x,valid,valid',region,graph,lo,hi,
    crit,hl,curve,dom,win,point,select⟩ := theorem_a_ii_actual_cutoff_quadratic_obstruction hΩ F
  let U' := bridgeAdmissionGeometry U (P+max B D)
  have retainedRoom : RKPilot.SmallStep.CompactFold.CommonCompletion.RetainedOriginalDetuningRoom U := by
    refine ⟨R,Rp,CW,CWp,?_⟩
    intro r hr L hL
    have c0 : center J=0 := by simp [J,canonicalDatum,center]
    exact win r hr L (by rwa [c0,sub_zero])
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
    B,Bp,D,D1,P,P1,U,φ,d,dp,completion,retainedRoom,valid,valid',crit,region,graph,lo,hi,hl,curve,?_⟩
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
    convergence,⟨H₁,H₁p,fun h hh w => ⟨response_endpoint_mem_firstEntry_with_room valid' h.property.1 w,linear h hh w⟩⟩,?_⟩
  intro collarJet D₀ D0 ε ep
  have p (w : Wing) : 0<r^2*trace w/2 := half_pos (mul_pos (sq_pos_of_pos rp) (positive w))
  obtain ⟨h,hh,violate⟩ := positive_trace_excludes_quadratic_correction rp Hp H₁p p linear
    (fun w => collarJet w (outerCollarEnd U.δ w) 0) D₀ D0 ε ep
  exact ⟨h,hh,violate⟩

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

/-! Retained construction: MatchedCommonCompletionReference. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualCommonReferenceDefectWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ C>0, ∃ K≥(1:ℝ), ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ margin>0, margin≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w margin,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ t, |t|≤3*U.δ → φ t=t^2) ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection) (g : Wing→Plane→ℝ→Plane),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L => φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H K (buf w).χ₁ (Sf w) (g w) ∧
        (∀ z v, (buf w).χ₁ z=1 →
          canonicalCompletedField w (r^2) old.κ (buf w).χ₁ (Sf w) z v=
            dividedPhysicalRate J φ w (r^2) z v) ∧
        (∀ z v, (buf w).χ₁ z=0 →
          canonicalCompletedField w (r^2) old.κ (buf w).χ₁ (Sf w) z v=
            (r^2*w.sign,r^2*w.sign*axisPartial (1,0) (Sf w) z-old.κ*(v-Sf w z)))) ∧
      ∀ θ : F.Param, ∀ h∈Ioc 0 H, ∀ w : Wing,
        let RK := originalMap (F.atParam θ) J φ w d (r^2) h
        let time := referenceTimeMap (Sf w) (g w) h
        let D := referenceIncrement (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
        let P := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
        (∀ z : Plane, ‖(D z).1‖≤C*h^3*r^4 ∧
          |(D z).2|≤(1+6*U.δ)*C*h^3*r^2 ∧
          |(P z).2-Sf w (P z).1|≤(1+6*U.δ+B)*C*h^3*r^2 ∧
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

set_option maxHeartbeats 4000000 in
/-- The first common exact-flow time-step plus RK-minus-flow increment
on the *actual reference graph*, for the accepted canonical family.
The artificial order-h² residual of the old completion is removed
by exact time evolution, and the increment has the correct uniform
h³r² normal factor. Neither a numerical invariant graph nor a
periodic high-jet admission is asserted here. -/
theorem theorem_a_ii_common_reference_defect_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualCommonReferenceDefectWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualCommonReferenceDefectWithRoom
  have parent := theorem_a_ii_actual_first_entry_linear_response_with_room hΩ F
  unfold ActualFirstEntryResponseWithRoom at parent
  obtain ⟨R,Rp,H,Hp,Bpair,Bpairp,Benh,Benhp,ℓenh,ℓenhp,A,A1,E,E1,M,Mp,W₀,W01,
    C₀,C₀p,K₀,K₀p,Q,Q1,ℓ,ℓp,B,Bp,D,D1,P,P1,U,φ,d,dp,old,
    retainedRoom,valid,valid',crit,region,graph,lo,hi,hL,curve,select⟩ := parent
  let cap := P+max B D
  let U' := bridgeAdmissionGeometry U cap
  have capP : 0<cap := by dsimp [cap]; linarith only [P1,le_max_right B D,D1]
  have rroom : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith only [valid.1],le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by linarith only [valid.1] : 0<2*U.δ)]; linarith only [valid.1]),
      mem_ball,dist_zero_right] at q
    exact q
  obtain ⟨m,mp,ms,b,bp,room⟩ := canonical_buffer_room valid.1 rroom
  let buf := fun w => Classical.choice (exists_completion_buffer valid w mp ms)
  have windows (w : Wing) : ∃ k≥(1:ℝ), ∀ ν∈Icc (0:ℝ) 1,
      ∀ Sf : Plane→ℝ, boundedJointJet 6 B Sf →
        (∀ z, ‖completedGraphBase w ν (buf w).χ₁ Sf z‖≤k) ∧
        ∀ z u, ‖completedGraphBase w ν (buf w).χ₁ Sf z-completedGraphBase w ν (buf w).χ₁ Sf u‖≤k*‖z-u‖ := by
    obtain ⟨k,k1,h⟩ := uniform_completed_graph_base (buf w) Bp.le
    exact ⟨k,k1,fun _ hn _ j => h hn j⟩
  choose k k1 kb using windows
  let K := max (k .attracting) (k .repelling)
  have K1 : 1≤K := (k1 _).trans (le_max_left ..)
  have Kp := zero_lt_one.trans_le K1
  have leK (w : Wing) : k w≤K := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let W := |U.Llo|+|U.Lhi|+1
  have Wp : 0<W := by dsimp [W]; positivity
  have det (L : ℝ) (h : L∈Icc (U.Llo-1) (U.Lhi+1)) : |L|≤W := by
    exact abs_le.mpr ⟨by dsimp [W]; linarith only [h.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [h.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  obtain ⟨Kf,Kf1,jet⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Kfp := zero_lt_one.trans_le Kf1
  have Btp := zero_lt_one.trans_le Bt1
  let α := Bt^3+1
  have α0 : 0≤α := by dsimp [α]; positivity
  have strip0 := zero_le_one.trans old.strip_one
  let R' := min R (min 1 (b/(old.strip+1)))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (div_pos bp (by positivity)))
  let H' := min H (min (1/(12*K)) (min (min m (1/32:ℝ)/(2*K))
    (min (1/(4*Bt*Kf)) (min (d/(8*Bt*Kf)) (min (1/(2*Kf)) (U.δ/(4*Bt*Kf)))))))
  have δp := valid.1
  have H'p : 0<H' := lt_min Hp (lt_min (by positivity)
    (lt_min (div_pos (lt_min mp (by norm_num)) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have faces : H'≤H ∧ H'≤1/(12*K) ∧ H'≤min m (1/32:ℝ)/(2*K) ∧
      H'≤1/(4*Bt*Kf) ∧ H'≤d/(8*Bt*Kf) ∧ H'≤1/(2*Kf) ∧ H'≤U.δ/(4*Bt*Kf) := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  have smallG : 3*H'*K≤1/4 := by
    have a := (le_div_iff₀ (by positivity : 0<12*K)).mp faces.2.1
    nlinarith only [a]
  have move : 2*H'*K≤min m (1/32:ℝ) := by
    have a := (le_div_iff₀ (by positivity : 0<2*K)).mp faces.2.2.1
    linarith only [a]
  have small : 2*H'*Bt*Kf≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp faces.2.2.2.1
    nlinarith only [a]
  have stay : 2*H'*Bt*Kf≤d/4 := by
    have a := (le_div_iff₀ (by positivity : 0<8*Bt*Kf)).mp faces.2.2.2.2.1
    nlinarith only [a]
  have flSmall : H'*Kf≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<2*Kf)).mp faces.2.2.2.2.2.1
    linarith only [a]
  have outRoom : H'*Bt*Kf≤U.δ/4 := by
    have a := (le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp faces.2.2.2.2.2.2
    nlinarith only [a]
  let C := physicalIncrementBudget Kf Bt H' (old.strip+3*U.δ+W) (old.strip*(B+1)) α
  have Cp : 0<C := by
    unfold C physicalIncrementBudget
    have cubic : 0<cubicDefectBound Kf Bt H' (old.strip+3*U.δ+W) (old.strip*(B+1)) :=
      zero_lt_one.trans_le (le_max_left ..)
    positivity
  refine ⟨R',R'p,H',H'p,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C,Cp,K,K1,U,φ,d,dp,old,m,mp,ms,buf,
    retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have vroom : r^2*old.strip≤b := by
    have a := (le_div_iff₀ (by positivity : 0<old.strip+1)).mp
      (hr.2.trans ((min_le_right ..).trans (min_le_right ..)) : r≤b/(old.strip+1))
    have e := mul_le_mul_of_nonneg_right νr strip0
    nlinarith only [a,e,rp]
  have physicalRoom (x v : ℝ) (hx : |x|≤2*U.δ+3*m) (hv : |v|≤old.strip) :
      ‖((x,x^2+r^2*v):Plane)‖≤d/2 := by
    rw [show ((x,x^2+r^2*v):Plane)=(x,x^2)+(0,r^2*v) by ext <;> simp]
    have e : ‖((0,r^2*v):Plane)‖≤b := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_le_iff,abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact ⟨bp.le,(mul_le_mul_of_nonneg_left hv (sq_nonneg r)).trans vroom⟩
    exact (norm_add_le ..).trans (by linarith only [room x hx,e])
  obtain ⟨Sf,f,V,BV,hflow,henh,data,refs,maps⟩ := select r rR
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :
      z.1-r^2*z.2+2*z.1*Sf w z+r^2*Sf w z*axisPartial (1,0) (Sf w) z=0 :=
    canonical_reference_buffer_tangent valid rp curve (refs w).1
      ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have times (w : Wing) : ∃ g : Plane→ℝ→Plane,
      ReferenceTimePaths w (r^2) old.κ H' K (buf w).χ₁ (Sf w) g := by
    have b := kb w (r^2) ⟨sq_nonneg r,ν1⟩ (Sf w) (refs w).1.joint
    exact exists_reference_time_paths H'p Kp.le smallG
      (fun z => (b.1 z).trans (leK w)) (fun z u => (b.2 z u).trans
        (mul_le_mul_of_nonneg_right (leK w) (norm_nonneg _)))
      ((refs w).1.joint.1.differentiable (by decide)) (tangent w)
  choose g paths using times
  refine ⟨Sf,f,g,hflow,henh,?_,?_⟩
  · intro w
    refine ⟨(data w).1,(data w).2,(refs w).1,paths w,?_,?_⟩
    · intro z v one
      have ne : (buf w).χ₁ z≠0 := by rw [one]; norm_num
      have xb := ((buf w).support₁ z ne).2.1
      have near : |z.1|<3*U.δ := by
        have b := abs_le.mpr xb
        linarith only [b,δp]
      obtain ⟨φ0,φ1,_⟩ := canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ)
        (fun t ht => by rw [canonical_parts,curve t ht]; simp) near
      exact canonical_field_agreement (sq_pos_of_pos rp) φ0 φ1 one
    · intro z v zero
      exact canonical_field_exterior v zero
  intro θ h hh w
  let T := F.atParam θ
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact (tables θ).1 | exact (tables θ).2.2.2.1
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,ea,eb,ca,cb⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ca' : |Cubic.alpha (oriented T w)|≤α := by
    cases w
    · exact ca
    · change |Cubic.alpha (inverseTable (F.atParam θ))|≤α
      rw [ea]; exact ca
  have cb' : |Cubic.beta (oriented T w)|≤α := by
    cases w
    · exact cb
    · change |Cubic.beta (inverseTable (F.atParam θ))|≤α
      rw [eb]; exact cb
  let D := referenceIncrement T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
  let P := referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (g w)
  have inc := canonical_reference_increment_bound (ρ:=ρ) (T:=T) valid ms rp r1 H'p dp Kp.le
    Kf1 Bt1 α0 strip0 Bp.le Wp.le curve physicalRoom (jet (r^2) ⟨sq_nonneg r,ν1⟩) det
    (refs w).1.joint (refs w).1.strip (tangent w) (paths w) move small stay flSmall outRoom ord row wt ca' cb'
  have hs : h∈Icc (-2*H') (2*H') := ⟨by linarith only [hh.1,H'p],by linarith only [hh.2,H'p]⟩
  have slope := (bounded_slope (show (1:ℕ)≤6 by decide) (refs w).1.joint).2
  refine ⟨?_,?_,?_⟩
  · intro z
    have b := inc h hh z
    refine ⟨b.1,b.2.1,?_,?_,?_,?_,?_⟩
    · have est := reference_residual_of_increment Bp.le
        (show (referenceTimeMap (Sf w) (g w) h z).2=(Sf w) (referenceTimeMap (Sf w) (g w) h z).1 from rfl)
        slope b.1 b.2.1
      change |(P z).2-Sf w (P z).1|≤(1+6*U.δ+B)*C*h^3*r^2
      have smallr : r^4≤r^2 := by
        have e := mul_le_mul_of_nonneg_right ν1 (sq_nonneg r)
        nlinarith only [e]
      exact est.trans (by nlinarith only [mul_le_mul_of_nonneg_left smallr (show 0≤B*C*h^3 from by
        have hp := hh.1
        positivity)])
    · change (g w z h).2+(buf w).χ₀ z*(z.2-(g w z h).2)=z.2
      rw [(paths w).frozen z h hs,sub_self,mul_zero,add_zero]
    · intro zero
      simp [referenceCommonStep,referenceIncrement,zero]
    · intro ambient eq
      exact reference_common_readback eq
    · intro nz
      rw [region]
      exact b.2.2 nz
  · intro z hz
    exact reference_step_agrees ((buf w).core_one z hz)
  · intro L hl
    have e := physical_entry_in_core (r:=r) (h:=h) valid (buf w) (show L∈Icc U.Llo U.Lhi from hl) hh.1
    refine ⟨⟨e.1.1,?_⟩,reference_step_agrees ((buf w).core_one _ e.2)⟩
    change collarOuterDist U.δ w (outerCollarEnd U.δ w)≤2*U'.driftHi*h*r^2
    unfold collarOuterDist
    rw [sub_self,mul_zero]
    have d := valid'.2.2.2.2.1
    have hp := hh.1
    change 0≤2*U'.driftHi*h*r^2
    positivity

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonResolvedReference. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualCommonNormalResolventWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ C>0, ∃ K≥(1:ℝ), ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ margin>0, margin≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w margin,
    ∃ γ>0, ∃ Mb≥0, ∃ Mc≥1, ∃ M≥1, ∃ MR≥0, ∃ Cr>0,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
theorem theorem_a_ii_common_normal_resolvent_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualCommonNormalResolventWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualCommonNormalResolventWithRoom
  have parent := theorem_a_ii_common_reference_defect_with_room hΩ F
  unfold ActualCommonReferenceDefectWithRoom at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C,Cp,K,K1,U,φ,d,dp,old,m,mp,ms,buf,
    retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,select⟩ := parent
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
    γ,γp,Mb,Mb0,MC,MC1,MM,MM1,MR,MR0,Cr,Crp,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,?_⟩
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

/-! Retained construction: MatchedCommonAmbientReference. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientCommonCompletionWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
        ReferenceTimePaths w (r^2) old.κ H Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H)) (2*H), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H)) (2*H), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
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
          ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)

set_option maxHeartbeats 5000000 in
theorem theorem_a_ii_ambient_common_completion_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCommonCompletionWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCommonCompletionWithRoom
  have parent := theorem_a_ii_common_normal_resolvent_with_room hΩ F
  unfold ActualCommonNormalResolventWithRoom at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C₀,C₀p,Kref,Kref1,U,φ,d,dp,old,m,mp,ms,buf,
    γ,γp,Mb,Mb0,MC,MC1,M,M1,MR,MR0,Cr,Crp,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let A := old.strip
  have A0 : 0≤A := zero_le_one.trans old.strip_one
  have δp := valid.1
  have room0 : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  have coeff (w : Wing) := uniform_ambient_rate (buf w) Bp.le M1 MC1 A0
  choose sat satsame Kwing Kwing1 rate using coeff
  let K := max (Kwing .attracting) (Kwing .repelling)
  have K1 : 1≤K := (Kwing1 _).trans (le_max_left ..)
  have K0 := zero_le_one.trans K1
  have Kp := zero_lt_one.trans_le K1
  have Kwle (w : Wing) : Kwing w≤K := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (defect_closed_support (buf w))
      (by simpa using (buf w).smooth₀)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qw Qw1 cutJ using cut
  let Q := max (Qw .attracting) (Qw .repelling)
  have Q1 : 1≤Q := (Qw1 _).trans (le_max_left ..)
  have Q0 := zero_le_one.trans Q1
  have Qle (w : Wing) : Qw w≤Q := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have χJ (w : Wing) (p : State) : FiniteJetBound 1 Q (fun q=> (buf w).χ₀ q.1) p := by
    have j := precompose_unit_jet (jet_point (jet_mono' (cutJ w) le_rfl (Qle w))) Q0
      (ContinuousLinearMap.fst ℝ Plane ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
        rw [one_mul]; exact norm_fst_le p)) p
    exact j.mono (by decide) le_rfl
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let P₀ := 1+9*U.δ/4+W+(A+2)
  have P₀1 : 1≤P₀ := by dsimp [P₀]; linarith only [δp,W0,A0]
  have Lbound (L : ℝ) (h : L∈Ioo (U.Llo-2) (U.Lhi+2)) : |L|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [h.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [h.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U A) : ‖p‖≤P₀ := by
    obtain ⟨x,l,v⟩ := mem
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨x.le.trans (by dsimp [P₀]; linarith only [W0,A0]),
      (Lbound _ l).trans (by dsimp [P₀]; linarith only [δp,A0])⟩,
      v.le.trans (by dsimp [P₀]; linarith only [δp,W0])⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P₀ P₀1
  obtain ⟨Kf,Kf1,kjet⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W W0
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Kfp := zero_lt_one.trans_le Kf1
  have Btp := zero_lt_one.trans_le Bt1
  let C := (3+4*P₀)*(2*Bt*Ks)
  have C0 : 0≤C := by positivity
  let D := 2*K+2*Q*(C+2*K)
  have Dp : 0<D := by dsimp [D]; positivity
  let E := (2+2*P₀)*(Bt*Ks)^2+K^2
  have Ep : 0<E := by positivity
  let R' := min R (min 1 (min (d/(16*(A+2))) (d/8)))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  let Hbase := min H (min (1/(8*K)) (min (min m (1/32:ℝ)/(2*K))
    (min (1/(4*Bt*Ks)) (min (1/(2*Bt*Kf)) (U.δ/(4*Bt*Ks))))))
  have Hbasep : 0<Hbase := lt_min Hp (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let Halign := min Hbase (1/(2*D*(B+1)))
  have Halignp : 0<Halign := lt_min Hbasep (by positivity)
  let H' := min Halign (min (1/γ) (γ/(4*(1+B)*E)))
  have H'p : 0<H' := lt_min Halignp (lt_min (by positivity) (by positivity))
  have alignFace : H'≤1/(2*D*(B+1)) := (min_le_left ..).trans (min_le_right ..)
  have gapFace : H'≤1/γ := (min_le_right ..).trans (min_le_left ..)
  have defectFace : H'≤γ/(4*(1+B)*E) := (min_le_right ..).trans (min_le_right ..)
  have faces : H'≤H ∧ H'≤1/(8*K) ∧ H'≤min m (1/32:ℝ)/(2*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*Kf) ∧ H'≤U.δ/(4*Bt*Ks) := by
    have e : H'≤Hbase := (min_le_left ..).trans (min_le_left ..)
    simpa only [Hbase,le_min_iff] using e
  have smG : 8*H'*K≤1 := by
    have e := (le_div_iff₀ (by positivity : 0<8*K)).mp faces.2.1
    nlinarith only [e]
  have move : 2*H'*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (by positivity : 0<2*K)).mp faces.2.2.1
    nlinarith only [e]
  have smS : H'*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.1
    nlinarith only [e]
  have smF : H'*Bt*Kf≤1/2 := by
    have e := (le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp faces.2.2.2.2.1
    nlinarith only [e]
  have oroom : H'*Bt*Ks≤U.δ/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.2.2
    nlinarith only [e]
  refine ⟨R',R'p,H',H'p,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νp := sq_pos_of_pos rp
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have facesR : r≤d/(16*(A+2)) ∧ r≤d/8 := by
    have e := hr.2
    exact ⟨e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  have vroom : r^2*(A+2)≤d/16 := by
    have e := (le_div_iff₀ (by positivity : 0<16*(A+2))).mp facesR.1
    have b := mul_le_mul_of_nonneg_right νr (show 0≤A+2 by positivity)
    nlinarith only [e,b]
  have νroom : r^2≤d/8 := νr.trans facesR.2
  have room := ambient_physical_room dp δp (sq_nonneg r) room0 vroom
  obtain ⟨Sf,f,refg,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have refPath (w : Wing) := reference_paths_shrink faces.1 (refs w).2.2.2.1
  have normal (w : Wing) := (refs w).2.2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have flows (w : Wing) : ∃ g : State→ℝ→State,
      AmbientTimeData w (r^2) old.κ H' K γ (buf w).χ₁ (Sf w) (sat w) g (refg w) := by
    have j := rate w ⟨sq_nonneg r,ν1⟩ (ref w).joint (refs w).2.2.2.2.1 (normal w).coeffNormal
    exact exists_actual_ambient_paths H'p K1 (sq_nonneg r) γp smG (satsame w) (ref w).strip (ref w).joint
      (tangent w) (normal w).coeffNormal.1.continuous (normal w).damping (refPath w)
      (fun p=>(j.1 p).mono le_rfl (Kwle w))
      (fun p=>(j.2 p).mono le_rfl (mul_le_mul_of_nonneg_left (Kwle w) (sq_nonneg r)))
  choose g flowspec using flows
  refine ⟨Sf,f,refg,g,hflow,henh,?_,?_⟩
  · intro w
    refine ⟨(refs w).1,(refs w).2.1,ref w,refPath w,flowspec w,?_⟩
    intro p ps nz
    exact ambient_local_physical_path (ρ:=ρ) valid ms H'p K0 νp ν1 smG move curve (ref w).strip room (flowspec w) p ps nz
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,fun w z=>(Vlaw w).2.2.1 z,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans faces.1⟩
  have hp := hh.1
  have ht : h∈Icc (-(2*H')) (2*H') := ⟨by linarith only [hp,H'p],by linarith only [hh.2,H'p]⟩
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have hs : h*Bt*Ks≤1/4 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le)).trans smS
  have hf : h*Bt*Kf≤1/2 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Kfp.le)).trans smF
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨sq_nonneg r,ν1⟩
  have localMap (p : State) (mem : p∈ambientSample U A) :
      RK p=scaledDividedMap (oriented T w) (r^2) (w.sign*h) p ∧
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*p.1.2)) U'.stageRegion w.sign h
        (chartInput φ (r^2) p.2 p.1) (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) p.2 p.1) := by
    have pbd := sampleBound p mem
    obtain ⟨x,l,v⟩ := mem
    have φq := curve p.1.1 (by linarith only [x,δp])
    have qr : ‖chartInput φ (r^2) p.2 p.1‖≤3*d/4 := by
      unfold chartInput liftHeight
      rw [φq]
      exact room _ _ x.le v.le
    have jr := kjet (r^2) ⟨sq_nonneg r,ν1⟩ p.1.2 (Lbound _ l)
    have plip (a b : Plane) (ha : ‖a‖≤d) (hb : ‖b‖≤d) :
        ‖vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) a-vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) b‖≤Kf*‖a-b‖ :=
      (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq=>((jr q (by simpa using hq)).regular.differentiableAt (by decide)))
        (fun q hq=>by rw [←norm_iteratedFDeriv_one]; exact (jr q (by simpa using hq)).2 1 (by decide))
        (by simpa using hb) (by simpa using ha)
    rw [region]
    apply scaled_stage_original_branch νp hp.le dp Ks1 Bt1 Kfp.le qr νroom φq _ hs hf row wt
      (sbd p (by linarith only [pbd]))
      (fun u v hu hv=>by simpa using slip p p (by linarith only [pbd]) (by linarith only [pbd]) u v hu hv) plip
    intro u hu
    apply curve
    have e := abs_add_le (u-p.1.1) p.1.1
    rw [sub_add_cancel] at e
    have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le
    nlinarith only [e,hu,x,δp,b,t,oroom]
  have Rjets (p : State) (mem : p∈ambientSample U A) :
      FiniteJetBound 1 (C*h) (fun q=>RK q-q) p ∧ FiniteJetBound 1 (r^2*C*h) (fun q=>(RK q).1-q.1) p := by
    apply local_rk_increment_from_scaled (fun q mq=>(localMap q mq).1) _ p mem
    intro q mq
    obtain ⟨rg,vb,fd⟩ := scaled_stage_output_regular (T:=oriented T w) P₀1 Ks1 Bt1 (by rw [τabs]; exact hs) row wt sbd slip sreg q (sampleBound q mq)
    have j := scaled_divided_increment_jets (ν:=r^2) (P:=P₀) (K:=Ks) (Bt:=Bt) (sq_nonneg r) ν1 P₀1 Ks1 Bt1
      (sampleBound q mq) (by rw [τabs]; exact hs) rg vb fd
    rw [τabs] at j
    exact j
  have treg := (flowspec w).short.regular h ht
  have freg (p : State) := ambient_time_increment_jets (flowspec w) (sq_nonneg r) K0 ⟨hp.le,hh.2⟩ H'p p
  have mapjets := ambient_common_increment_jets valid ms (buf w) (sq_nonneg r) hp.le K0 C0 Q0
    (ref w).strip treg freg Rjets (χJ w)
  have rkreg (p : State) (mem : p∈ambientSample U A) : ContDiffAt ℝ 1 RK p :=
    (((Rjets p mem).1.regular).add (contDiffAt_id (x:=p))).congr_of_eventuallyEq (Eventually.of_forall fun q=>by simp)
  have mask (p : State) (hv : |p.2|<A+2) := ambient_anchor_readback valid ms (buf w) (ref w).strip rkreg treg p hv
  have hvStrip (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|<A+2 := by
    have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at b
    have s : |p.2-Sf w p.1|≤1 := ps
    linarith only [b,s,(ref w).strip p.1]
  have mapEq (p : State) (ps : p∈normalStrip (Sf w)) :
      P p=time p+(buf w).χ₀ p.1 • (RK p-time p) := by
    unfold P ambientCommonMap commonMap
    rw [mask p (hvStrip p ps)]
    rfl
  have defect (p : State) (ps : p∈normalStrip (Sf w)) : ‖P p-time p‖≤E*h^2 := by
    rw [mapEq p ps,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    by_cases nz : (buf w).χ₀ p.1=0
    · rw [nz,abs_zero,zero_mul]; positivity
    have mem := defect_base_in_sample valid ms (defect_closed_support (buf w) _ nz) (hvStrip p ps)
    have pbd := sampleBound p mem
    have pbd' : ‖p‖≤P₀+1 := by linarith only [pbd]
    obtain ⟨_,ud,_⟩ := scaled_stage_output_regular (T:=oriented T w) P₀1 Ks1 Bt1 (by rw [τabs]; exact hs) row wt sbd slip sreg p pbd
    have ue := scaled_stage_euler (T:=oriented T w) (ν:=r^2) (τ:=w.sign*h) (p:=p)
      ord Ks1 Bt1 (by rw [τabs]; exact hs) row wt (sbd p pbd')
      (fun u v hu hv=>by simpa using slip p p pbd' pbd' u v hu hv)
    have xb : |p.1.1|≤P₀ := (norm_fst_le p.1).trans ((norm_fst_le p).trans pbd)
    have e := scaled_divided_euler (sq_nonneg r) ν1 (zero_le_one.trans P₀1) xb ud ue
    rw [τabs,←(localMap p mem).1] at e
    let G := ambientCompletedRate w (r^2) old.κ (buf w).χ₁ (Sf w) (sat w)
    have cg : G p=w.sign • (((-(r^2)*p.2,0):Plane),p.1.1-r^2*p.1.2+2*p.1.1*p.2) := by
      unfold G
      rw [ambient_rate_agreement (tangent w) (satsame w _ (hvStrip p ps).le)]
      have one := (buf w).buffer p.1 nz p.1 (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
      unfold dividedAmbientRate canonicalCompletedField
      rw [one]
      apply Prod.ext
      · apply Prod.ext
        · dsimp; ring
        · simp
      · dsimp; ring
    have rkE : ‖RK p-p-h • G p‖≤(2+2*P₀)*(h*Bt*Ks)^2 := by
      rw [cg,smul_smul,show h*w.sign=w.sign*h by ring]
      exact e
    have fe : ‖time p-p-h • G p‖≤K^2*h^2 := by
      have f := (flowspec w).short.valueEuler p h ht
      rwa [abs_of_pos hp] at f
    have err : ‖RK p-time p‖≤E*h^2 := by
      rw [show RK p-time p=(RK p-p-h • G p)-(time p-p-h • G p) by abel]
      exact (norm_sub_le ..).trans ((add_le_add rkE fe).trans_eq (by dsimp [E]; ring))
    have range := (buf w).range₀ p.1
    rw [abs_of_nonneg range.1]
    exact (mul_le_mul range.2 err (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have gapSmall : γ*h≤1 := by
    have e := (le_div_iff₀ γp).mp (hh.2.trans gapFace)
    linarith only [e]
  have defectSmall : (1+B)*E*h≤γ/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*(1+B)*E)).mp (hh.2.trans defectFace)
    nlinarith only [e]
  have margin := ambient_numerical_strip_margin γp Bp.le Ep.le hp gapSmall defectSmall
    (bounded_slope (by decide : (1:ℕ)≤6) (ref w).joint).2
    (fun p ps=>(flowspec w).normal p ps h ⟨hp.le,hh.2⟩ |>.2) defect
  have mapsH := maps h hH w
  have alignSmall : r^2*D*h*(B+1)≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<2*D*(B+1))).mp (hh.2.trans alignFace)
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*(B+1) by positivity)
    nlinarith only [a,e]
  have readback (z : Plane) : P (z,Sf w z)=referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w) z :=
    reference_common_readback ((flowspec w).reference z h ht)
  refine ⟨fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2,mask p hv⟩,?_,?_,?_,?_,?_⟩
  · intro p ps
    have hv := hvStrip p ps
    have eq : P p=time p+(buf w).χ₀ p.1 • (RK p-time p) := by
      unfold P ambientCommonMap commonMap
      rw [mask p hv]
      rfl
    refine ⟨?_,defect p ps,margin p ps,?_,?_,?_⟩
    · change (P p).1.2=p.1.2
      rw [eq]
      have l := (flowspec w).frozen p h ht
      change (time p).1.2=p.1.2 at l
      change (time p).1.2+(buf w).χ₀ p.1*(p.1.2-(time p).1.2)=p.1.2
      rw [l]; ring
    · intro z; change P p=time p; rw [eq,z,zero_smul,add_zero]
    · intro z; change P p=RK p; rw [eq,(buf w).core_one _ z,one_smul]; abel
    · intro nz; exact localMap p (defect_base_in_sample valid ms (defect_closed_support (buf w) _ nz) hv)
  · intro S Y E sstrip ystrip sl yl dif
    have cap (S : Plane→ℝ) (ss : ∀ z, (z,S z)∈normalStrip (Sf w)) (z : Plane) : |S z|≤A+1 := by
      have e := abs_add_le (S z-Sf w z) (Sf w z)
      rw [sub_add_cancel] at e
      have b : |S z-Sf w z|≤1 := ss z
      linarith only [e,b,(ref w).strip z]
    exact numerical_aligned_source_secant (show 0≤r^2*D*h by positivity) (by linarith only [Bp])
      alignSmall (cap S sstrip) (cap Y ystrip) sl yl dif (fun p hv=>(mapjets p hv).2)
  · intro z
    refine ⟨readback z,?_⟩
    change |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
      (V w (P (z,Sf w z)).1-normalTransport (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2
    rw [readback z]
    exact (mapsH.1 z).2.2.2.2.1
  · obtain ⟨σ,sl,sr,_,_⟩ := numerical_graph_base_inverse (P:=P) (S:=Sf w)
      (A:=A) (C:=r^2*D*h) (L:=B+1) (by positivity) (by linarith only [Bp]) alignSmall
      (fun z=>((ref w).strip z).trans (by linarith))
      (fun z u=>((bounded_slope (by decide : (1:ℕ)≤6) (ref w).joint).2 z u).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      (fun p hv=>(mapjets p hv).2)
    refine ⟨σ,sl,sr,?_⟩
    intro z
    let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
    let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
    let P_ref := referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
    have target : (P_ref (σ z)).1=z := by
      change (referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w) (σ z)).1=z
      rw [←readback (σ z)]
      exact sr z
    have a : |(P_ref (σ z)).2-Sf w (P_ref (σ z)).1-h^3*r^2*R3 (P_ref (σ z)).1|≤Cr*h^4*r^2 :=
      (mapsH.1 (σ z)).2.2.2.1
    have b : |(P_ref (σ z)).2-Sf w (P_ref (σ z)).1-r^2*h^2*(V w (P_ref (σ z)).1-
        normalTransport c (refg w) h (V w) (P_ref (σ z)).1)|≤Cr*h^4*r^2 :=
      (mapsH.1 (σ z)).2.2.2.2.1
    rw [target] at a b
    change |(P (σ z,Sf w (σ z))).2-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
      |(P (σ z,Sf w (σ z))).2-Sf w z-r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)|≤Cr*h^4*r^2 ∧ _
    rw [readback (σ z)]
    refine ⟨a,b,?_⟩
    have ph := physical_normal_residual_readback φ (x:=z.1) (sq_nonneg r) b
    change |(liftHeight φ (r^2) z.1 (P (σ z,Sf w (σ z))).2).2-
      (liftHeight φ (r^2) z.1 (Sf w z+r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z))).2|≤Cr*h^4*r^4
    rw [readback (σ z)]
    exact ph.trans_eq (show r^2*(Cr*h^4*r^2)=Cr*h^4*r^4 by ring)
  · intro L hl
    have parentEntry := mapsH.2.2 L hl
    have core := (physical_entry_in_core (r:=r) (h:=h) valid (buf w) (show L∈Icc U.Llo U.Lhi from hl) hp).2
    refine ⟨parentEntry.1,fun v vs=>?_⟩
    have hv := hvStrip ((outerCollarEnd U.δ w,L),v) vs
    change P ((outerCollarEnd U.δ w,L),v)=RK ((outerCollarEnd U.δ w,L),v)
    unfold P ambientCommonMap commonMap
    rw [show anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) ((outerCollarEnd U.δ w,L),v)=
      maskedDifference (buf w).χ₀ (localDifference RK time) ((outerCollarEnd U.δ w,L),v) from mask _ hv]
    exact common_masked_agreement ((buf w).core_one _ core)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonDerivativeDefect. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientDerivativeDefectWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
          ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)

set_option maxHeartbeats 5500000 in
/-- Uniform cubic value and first state-derivative defect on the actual
canonical common ambient strip, with a separate ν=r² base factor.
The witness is extracted from R10 rather than constructed anew. -/
theorem theorem_a_ii_ambient_derivative_defect_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientDerivativeDefectWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientDerivativeDefectWithRoom
  have parent := theorem_a_ii_ambient_common_completion_with_room hΩ F
  unfold ActualAmbientCommonCompletionWithRoom at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let A := old.strip
  have A0 : 0≤A := zero_le_one.trans old.strip_one
  have δp := valid.1
  have K0 := zero_le_one.trans K1
  have Kp := zero_lt_one.trans_le K1
  have room0 : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (defect_closed_support (buf w))
      (by simpa using (buf w).smooth₀)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qw Qw1 cutJ using cut
  let Q := max (Qw .attracting) (Qw .repelling)
  have Q1 : 1≤Q := (Qw1 _).trans (le_max_left ..)
  have Q0 := zero_le_one.trans Q1
  have Qle (w : Wing) : Qw w≤Q := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have χJ (w : Wing) (p : State) : FiniteJetBound 1 Q (fun q=> (buf w).χ₀ q.1) p := by
    have j := precompose_unit_jet (jet_point (jet_mono' (cutJ w) le_rfl (Qle w))) Q0
      (ContinuousLinearMap.fst ℝ Plane ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
        rw [one_mul]; exact norm_fst_le p)) p
    exact j.mono (by decide) le_rfl
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let P₀ := 1+9*U.δ/4+W+(A+2)
  have P₀1 : 1≤P₀ := by dsimp [P₀]; linarith only [δp,W0,A0]
  have Lbound (L : ℝ) (h : L∈Ioo (U.Llo-2) (U.Lhi+2)) : |L|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [h.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [h.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U A) : ‖p‖≤P₀ := by
    obtain ⟨x,l,v⟩ := mem
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨x.le.trans (by dsimp [P₀]; linarith only [W0,A0]),
      (Lbound _ l).trans (by dsimp [P₀]; linarith only [δp,A0])⟩,
      v.le.trans (by dsimp [P₀]; linarith only [δp,W0])⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P₀ P₀1
  obtain ⟨Kf,Kf1,kjet⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W W0
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Kfp := zero_lt_one.trans_le Kf1
  have Btp := zero_lt_one.trans_le Bt1
  let C_RK := dividedTaylorBudget P₀ Bt Ks
  let C_F := localFlowTaylorBudget P₀ K
  let C := C_RK+C_F
  let Cd := 2*Q*C
  have CRK0 : 0≤C_RK := by unfold C_RK dividedTaylorBudget scaledSecondRemainderBudget scaledFirstRemainderBudget; positivity
  have CFp : 0<C_F := by unfold C_F localFlowTaylorBudget; positivity
  have Cp : 0<C := add_pos_of_nonneg_of_pos CRK0 CFp
  have Cdp : 0<Cd := by dsimp [Cd]; positivity
  have C_le : C≤Cd := by
    unfold Cd
    nlinarith only [mul_le_mul_of_nonneg_right Q1 Cp.le,Cp.le]
  let lam := min old.κ (7*U.δ/8)
  let M := old.κ+5*U.δ
  let Ls := B+1
  have lamp : 0<lam := lt_min old.κ_pos (by positivity)
  have Mp : 0<M := add_pos_of_pos_of_nonneg old.κ_pos (by positivity)
  have Ls1 : 1≤Ls := by dsimp [Ls]; linarith only [Bp]
  have Lsp : 0<Ls := zero_lt_one.trans_le Ls1
  let Rbase := min R (min 1 (min (d/(16*(A+2))) (d/8)))
  have Rbasep : 0<Rbase := lt_min Rp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  let R' := min Rbase (lam/(16*Ls*D))
  have R'p : 0<R' := lt_min Rbasep (by positivity)
  let Hlimits := min 1 (min (1/(4*K)) (min (min m (1/32:ℝ)/(4*K))
    (min (1/(4*Bt*Ks)) (min (1/(2*Bt*Kf)) (U.δ/(4*Bt*Ks))))))
  let Hextra := min (1/D) (min (1/(2*D*Ls)) (min (1/M) (lam/(4*(3*K^2+Cd)))))
  have Hlimitsp : 0<Hlimits := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let H' := min (min H Hlimits) Hextra
  have H'p : 0<H' := lt_min (lt_min Hp Hlimitsp) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H := (min_le_left ..).trans (min_le_left ..)
  have extra : H'≤1/D ∧ H'≤1/(2*D*Ls) ∧ H'≤1/M ∧ H'≤lam/(4*(3*K^2+Cd)) := by
    simpa only [Hextra,le_min_iff] using (min_le_right (min H Hlimits) Hextra : H'≤Hextra)
  have faces : H'≤1 ∧ H'≤1/(4*K) ∧ H'≤min m (1/32:ℝ)/(4*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*Kf) ∧ H'≤U.δ/(4*Bt*Ks) := by
    simpa only [Hlimits,le_min_iff] using ((min_le_left (min H Hlimits) Hextra).trans (min_le_right H Hlimits) : H'≤Hlimits)
  have smG : 4*H'*K≤1 := by
    have e := (le_div_iff₀ (by positivity : 0<4*K)).mp faces.2.1
    nlinarith only [e]
  have move : 4*H'*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (by positivity : 0<4*K)).mp faces.2.2.1
    nlinarith only [e]
  have smS : H'*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.1
    nlinarith only [e]
  have smF : H'*Bt*Kf≤1/2 := by
    have e := (le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp faces.2.2.2.2.1
    nlinarith only [e]
  have oroom : H'*Bt*Ks≤U.δ/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.2.2
    nlinarith only [e]
  refine ⟨R',R'p,H',H'p,H,facesH,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have hrb : r≤Rbase := hr.2.trans (min_le_left ..)
  have r1 : r≤1 := hrb.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νp := sq_pos_of_pos rp
  have rR : r∈Ioc 0 R := ⟨rp,hrb.trans (min_le_left ..)⟩
  have gapRadius : 4*Ls*r^2*D≤lam/4 := by
    have e := (le_div_iff₀ (by positivity : 0<16*Ls*D)).mp (hr.2.trans (min_le_right Rbase (lam/(16*Ls*D))))
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left νr (by positivity : 0≤4*Ls)) Dp.le
    nlinarith only [e,b]
  have facesR : r≤d/(16*(A+2)) ∧ r≤d/8 := by
    have e := hrb
    exact ⟨e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  have vroom : r^2*(A+2)≤d/16 := by
    have e := (le_div_iff₀ (by positivity : 0<16*(A+2))).mp facesR.1
    have b := mul_le_mul_of_nonneg_right νr (show 0≤A+2 by positivity)
    nlinarith only [e,b]
  have νroom : r^2≤d/8 := νr.trans facesR.2
  have room := ambient_physical_room dp δp (sq_nonneg r) room0 vroom
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flowspec (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans facesH⟩
  have hp := hh.1
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have hs : h*Bt*Ks≤1/4 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le)).trans smS
  have hf : h*Bt*Kf≤1/2 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Kfp.le)).trans smF
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨sq_nonneg r,ν1⟩
  have localMap (p : State) (mem : p∈ambientSample U A) :
      RK p=scaledDividedMap (oriented T w) (r^2) (w.sign*h) p ∧
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*p.1.2)) U'.stageRegion w.sign h
        (chartInput φ (r^2) p.2 p.1) (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) p.2 p.1) := by
    have pbd := sampleBound p mem
    obtain ⟨x,l,v⟩ := mem
    have φq := curve p.1.1 (by linarith only [x,δp])
    have qr : ‖chartInput φ (r^2) p.2 p.1‖≤3*d/4 := by
      unfold chartInput liftHeight
      rw [φq]
      exact room _ _ x.le v.le
    have jr := kjet (r^2) ⟨sq_nonneg r,ν1⟩ p.1.2 (Lbound _ l)
    have plip (a b : Plane) (ha : ‖a‖≤d) (hb : ‖b‖≤d) :
        ‖vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) a-vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) b‖≤Kf*‖a-b‖ :=
      (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq=>((jr q (by simpa using hq)).regular.differentiableAt (by decide)))
        (fun q hq=>by rw [←norm_iteratedFDeriv_one]; exact (jr q (by simpa using hq)).2 1 (by decide))
        (by simpa using hb) (by simpa using ha)
    rw [region]
    apply scaled_stage_original_branch νp hp.le dp Ks1 Bt1 Kfp.le qr νroom φq _ hs hf row wt
      (sbd p (by linarith only [pbd]))
      (fun u v hu hv=>by simpa using slip p p (by linarith only [pbd]) (by linarith only [pbd]) u v hu hv) plip
    intro u hu
    apply curve
    have e := abs_add_le (u-p.1.1) p.1.1
    rw [sub_add_cancel] at e
    have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le
    nlinarith only [e,hu,x,δp,b,t,oroom]
  have h1 : h≤1 := hh.2.trans faces.1
  have stepSmall : D*h≤1 := by
    have e := (le_div_iff₀ Dp).mp (hh.2.trans extra.1)
    linarith only [e]
  have baseSmall : r^2*D*h*Ls≤1/2 := by
    have e := (le_div_iff₀ (by positivity : 0<2*D*Ls)).mp (hh.2.trans extra.2.1)
    have a := mul_le_mul_of_nonneg_right ν1 (by positivity : 0≤D*h*Ls)
    nlinarith only [e,a]
  have timeSmall : h*M≤1 := (le_div_iff₀ Mp).mp (hh.2.trans extra.2.2.1)
  have gapTime : h*(3*K^2+Cd)≤lam/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*(3*K^2+Cd))).mp (hh.2.trans extra.2.2.2)
    nlinarith only [e]
  have stepMove : 4*h*K≤min m (1/32:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ)≤4)) K0).trans move
  have stepRoom : 4*h*K≤1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ)≤4)) K0).trans smG
  have Rjets (p : State) (mem : p∈ambientSample U A) :
      FiniteJetBound 1 (C_RK*h^3) (fun q=>RK q-localSecondPolynomial (r^2) (w.sign*h) q) p ∧
      FiniteJetBound 1 (r^2*C_RK*h^3) (fun q=>(RK q-localSecondPolynomial (r^2) (w.sign*h) q).1) p := by
    have j := scaled_divided_second_taylor (T:=oriented T w) (sq_nonneg r) ν1 P₀1 Bt1 Ks1
      (by rw [τabs]; exact h1) (by rw [τabs]; exact hs) ord row wt sbd slip sreg (sampleBound p mem)
    rw [τabs] at j
    have near : ∀ᶠ q in 𝓝 p, q∈ambientSample U A := (ambient_sample_open U A).mem_nhds mem
    exact ⟨j.1.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [←(localMap q hq).1]),
      j.2.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [←(localMap q hq).1])⟩
  have localDefect (p : State) (hv : |p.2|≤A+1) (hsupp : p.1∈tsupport (buf w).χ₀) :
      FiniteJetBound 1 (C*h^3) (fun q=>RK q-time q) p ∧
      FiniteJetBound 1 (r^2*C*h^3) (fun q=>(RK q).1-(time q).1) p := by
    have mem := defect_base_in_sample valid ms (defect_tsupport_subset (buf w) hsupp) (show |p.2|<A+2 by linarith)
    obtain ⟨rk,rb⟩ := Rjets p mem
    obtain ⟨ft,fb⟩ := ambient_buffer_flow_taylor valid mp ms (buf w) (sq_nonneg r) ν1 K0 Hp P₀1
      ⟨hp.le,hH.2⟩ stepMove stepRoom (flowspec w).short (satsame w) (tangent w) sampleBound hv hsupp
    refine ⟨((rk.sub ft).mono le_rfl (by dsimp [C]; apply le_of_eq; ring)).congr_eventuallyEq
      (Eventually.of_forall fun q=>?_),
      ((rb.sub fb).mono le_rfl (by dsimp [C]; apply le_of_eq; ring)).congr_eventuallyEq
      (Eventually.of_forall fun q=>?_)⟩
    · change RK q-localSecondPolynomial (r^2) (w.sign*h) q-(time q-localSecondPolynomial (r^2) (w.sign*h) q)=RK q-time q
      abel
    · change (RK q).1-(localSecondPolynomial (r^2) (w.sign*h) q).1-
        ((time q).1-(localSecondPolynomial (r^2) (w.sign*h) q).1)=(RK q).1-(time q).1
      abel
  obtain ⟨mapjets,margins,align,refvalue,target,entry⟩ := maps h hH w
  have aj (p : State) (hv : |p.2|<A+2) :
      anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
        maskedDifference (buf w).χ₀ (localDifference RK time) p := (mapjets p hv).2.2
  have mask (p : State) (hv : |p.2|≤A+1) :=
    ambient_masked_second_defect (buf w) (sq_nonneg r) hp.le Cp.le Q0 aj localDefect (χJ w) hv
  have hvStrip (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|≤A+1 := by
    have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at b
    have s : |p.2-Sf w p.1|≤1 := ps
    linarith only [b,s,(ref w).strip p.1]
  refine ⟨mapjets,?_,?_,margins,align,refvalue,target,entry⟩
  · intro p ps
    have hv := hvStrip p ps
    refine ⟨(mask p hv).1,(mask p hv).2,?_⟩
    intro supp
    have mem := defect_base_in_sample valid ms (defect_tsupport_subset (buf w) supp) (show |p.2|<A+2 by linarith)
    have j := localDefect p hv supp
    exact ⟨(localMap p mem).1,(localMap p mem).2,
      j.1.mono le_rfl (mul_le_mul_of_nonneg_right C_le (pow_nonneg hp.le 3)),
      j.2.mono le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C_le (sq_nonneg r)) (pow_nonneg hp.le 3))⟩
  · intro S sr ss slope
    obtain ⟨σ,_,sl,sr',_,_,si,_,_⟩ := align S S 0 ss ss slope slope (fun _=>by simp)
    have capS (z : Plane) : |S z|≤A+1 := hvStrip (z,S z) (ss z)
    have hd := numerical_aligned_height_derivative (P:=P) (S:=S) (σ:=σ) Ls1
      (show 0≤r^2*D*h by positivity) (show 0≤D*h by positivity)
      baseSmall stepSmall capS sr slope sl sr' si (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩)
    refine ⟨σ,sl,sr',si,fun z=>?_⟩
    let p := (σ z,S (σ z))
    have hv := hvStrip p (ss (σ z))
    have hv' : |p.2|<A+2 := by linarith only [hv]
    obtain ⟨idif,hdif,hbd⟩ := hd z
    have Pd : DifferentiableAt ℝ P p := by
      have reg := ((mapjets p hv').1.regular.add (contDiffAt_id (x:=p)))
      have e : ContDiffAt ℝ 1 P p := reg.congr_of_eventuallyEq (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
      exact e.differentiableAt (by decide)
    have readback := numerical_multiplier_normal_readback sr' Pd hdif
    have vcol := numerical_vertical_column_consistency Hp ⟨hp.le,hH.2⟩
      (flowspec w).short (mask p hv).1 (mapjets p hv').2.1
    rw [ambient_vertical_column (ref w).joint (buf w).smooth₁ (satsame w) (tangent w) hv'] at vcol
    have vc := completed_vertical_coefficient_bounds valid old (buf w) p.1
    have gap := fixed_target_multiplier_gap hp lamp (sq_nonneg r) Dp.le Cdp.le Ls1 h1 timeSmall gapTime gapRadius
      vc.1 vc.2 vcol.1 vcol.2 hbd
    exact ⟨idif,hdif,hbd,readback,gap⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonSecantContraction. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientSecantContractionWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
          ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)

set_option maxHeartbeats 4000000 in
/-- Uniform fixed-target nonlinear C⁰ secant contraction on the
original strip/slope C¹ test graphs of the actual R11 map. The
interpolation varies these input graphs, not the completion witness. -/
theorem theorem_a_ii_ambient_secant_contraction_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientSecantContractionWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientSecantContractionWithRoom
  have parent := theorem_a_ii_ambient_derivative_defect_with_room hΩ F
  unfold ActualAmbientDerivativeDefectWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  refine ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r hr
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  intro h hh w
  let RK := originalMap (F.atParam θ) (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Q := 1-min old.κ (7*U.δ/8)*h/2
  let C := r^2*D*h
  have hp := hh.1
  have C0 : 0≤C := by positivity
  have lamp : 0<min old.κ (7*U.δ/8) := lt_min old.κ_pos (by have a := valid.1; positivity)
  have Qlt : Q<1 := by dsimp [Q]; have a := mul_pos lamp hp; linarith only [a]
  obtain ⟨mapjets,defect,mult,margins,align,refvalue,target,entry⟩ := maps h hh w
  have ref := (refs w).2.2.1
  have inverse (S : Plane→ℝ) (sr : ContDiff ℝ 1 S)
      (ss : ∀ z, (z,S z)∈normalStrip (Sf w)) (sl : ∀ z u, |S z-S u|≤(B+1)*‖z-u‖) :
      ∃ σ : Plane→Plane,
        Function.LeftInverse σ (numericalGraphBase P S) ∧
        Function.RightInverse σ (numericalGraphBase P S) ∧
        (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
        ∀ z, DifferentiableAt ℝ σ z ∧ |numericalFixedTargetMultiplier P S σ z|≤Q := by
    obtain ⟨σ,sl',sr',lip,law⟩ := mult S sr ss sl
    exact ⟨σ,sl',sr',lip,fun z=>⟨(law z).1,(law z).2.2.2.2⟩⟩
  have sfReg : ContDiff ℝ 1 (Sf w) := ref.joint.1.of_le (by decide)
  have sfStrip (z : Plane) : (z,Sf w z)∈normalStrip (Sf w) := by simp [normalStrip]
  have sfSlope (z u : Plane) : |Sf w z-Sf w u|≤(B+1)*‖z-u‖ := by
    have e := (bounded_slope (by decide : (1:ℕ)≤6) ref.joint).2 z u
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨σ,_,_,_,mref⟩ := inverse (Sf w) sfReg sfStrip sfSlope
  have Q0 : 0≤Q := (abs_nonneg _).trans (mref 0).2
  have sec : NumericalInterpolationSecant P (Sf w) (B+1) C Q :=
    numerical_interpolation_secant C0 ref.strip
      (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩) inverse
  exact ⟨mapjets,defect,mult,⟨Q0,Qlt⟩,sec,margins,align,refvalue,target,entry⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
