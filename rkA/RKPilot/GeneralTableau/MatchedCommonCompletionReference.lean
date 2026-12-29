module
public import RKPilot.GeneralTableau.MatchedCommonCompletionIncrement
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! First value-level construction for the common exact-flow-plus-defect
route. The newly extended field and its reference time paths are
chosen without any tableau or step. The assertion is deliberately on
the reference graph: no ambient-periodic high-jet numerical admission
is asserted. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The correct factor in the reference residual survives the base
displacement. This is the value form of target alignment, without
an inverse-base differentiability premise. -/
theorem reference_residual_of_increment {Sf : Plane→ℝ} {R D : State} {B Cb Cn : ℝ}
    (B0 : 0≤B) (inv : R.2=Sf R.1)
    (slope : ∀ a b, |Sf a-Sf b|≤B*‖a-b‖)
    (base : ‖D.1‖≤Cb) (normal : |D.2|≤Cn) :
    |(R+D).2-Sf (R+D).1|≤Cn+B*Cb := by
  change |R.2+D.2-Sf (R.1+D.1)|≤_
  rw [inv,show Sf R.1+D.2-Sf (R.1+D.1)=D.2+(Sf R.1-Sf (R.1+D.1)) by ring]
  refine (abs_add_le ..).trans (add_le_add normal ?_)
  have b := slope R.1 (R.1+D.1)
  rw [show R.1-(R.1+D.1)=-D.1 by abel,norm_neg] at b
  exact b.trans (mul_le_mul_of_nonneg_left base B0)

/-- On both wings, when the defect cutoff is one, the on-graph
completion is the original RK step, including the actual endpoint
normal height. -/
theorem reference_step_agrees {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {w : Wing} {d ν h : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} {z : Plane} (one : χ z=1) :
    referenceCommonStep T J φ w d ν h χ Sf g z=originalMap T J φ w d ν h (z,Sf z) := by
  unfold referenceCommonStep referenceIncrement
  rw [one,one_smul]
  abel

/-- The exact first-entry endpoint is in the original first-entry set;
the new construction has not moved it. -/
theorem physical_entry_in_core {U : Uniform} {w : Wing} {m : ℝ}
    (valid : U.valid) (buf : CompletionBuffer U w m)
    {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) {r h : ℝ} (hp : 0<h) :
    outerCollarEnd U.δ w∈collarFirstEntry U w r h ∧
      (outerCollarEnd U.δ w,L)∈buf.core := by
  have hx : outerCollarEnd U.δ w∈collar U.δ w := by
    cases w <;> simp only [outerCollarEnd,collar,mem_Icc] <;> constructor <;> linarith only [valid.1]
  refine ⟨⟨hx,?_⟩,buf.core_collar ⟨hx,hl⟩⟩
  unfold collarOuterDist
  rw [sub_self,mul_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) valid.2.2.2.2.1.le) hp.le) (sq_nonneg r)

/-- Explicit statement of the new common-completion value step. All
physical fields, sections and the flow admission refer to the already
accepted geometry. The field and normal reference have been chosen
before theta and h; the result is for the canonical normalized datum
and the full admitted detuning interval on both wings. -/
def ActualCommonReferenceDefect {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ C>0, ∃ K≥(1:ℝ), ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ margin>0, margin≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w margin,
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
theorem theorem_a_ii_common_reference_defect {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualCommonReferenceDefect (ρ:=ρ) F := by
  classical
  unfold ActualCommonReferenceDefect
  have parent := theorem_a_ii_actual_first_entry_linear_response hΩ F
  unfold ActualFirstEntryResponse at parent
  obtain ⟨R,Rp,H,Hp,Bpair,Bpairp,Benh,Benhp,ℓenh,ℓenhp,A,A1,E,E1,M,Mp,W₀,W01,
    C₀,C₀p,K₀,K₀p,Q,Q1,ℓ,ℓp,B,Bp,D,D1,P,P1,U,φ,d,dp,old,
    valid,valid',crit,region,graph,lo,hi,hL,curve,select⟩ := parent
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
    valid,valid',crit,region,graph,lo,hi,curve,?_⟩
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
