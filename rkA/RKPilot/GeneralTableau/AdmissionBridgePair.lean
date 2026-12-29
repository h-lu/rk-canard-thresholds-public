module
public import RKPilot.GeneralTableau.AdmissionBridgeFlowWing

/-! Simultaneous selection of the actual flow bridge and original
RK high-jet glued graphs, with a common physical geometry. The
proved full-wing upper drift budget is 3 rather than 1; the old
flow and numerical collar budgets remain valid. The graph and
drift budget update changes no physical region or interval. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

def bridgeAdmissionGeometry (U : Uniform) (cap : ℝ) : Uniform :=
  {U with graphBound := cap, driftHi := 3}

theorem bridgeAdmissionGeometry_valid {U : Uniform} (valid : U.valid) {cap : ℝ} (cp : 0<cap) :
    (bridgeAdmissionGeometry U cap).valid :=
  ⟨valid.1,valid.2.1,cp,valid.2.2.2.1,by change (0:ℝ)<3; norm_num,valid.2.2.2.2.2⟩

variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 2600000 in
/-- On a common independent rectangle the same transported high-jet
collars give actual flow admissions and numerical admittedGraphs.
The full numerical mapOK laws are not asserted by this theorem. -/
theorem uniform_actual_high_glued_pair (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0, ∃ D≥(1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      let U' := bridgeAdmissionGeometry U (P+max B D)
      U.valid ∧ U'.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧
      (∀ J∈G, critical J U' (φ J)) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U'.Llo U'.Lhi, ∀ p∈U'.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U'.Llo U'.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R,
        (∃ (Sf : Wing→Plane→ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
          ∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            Zf.m w=(fun x L => φ J x+r^2*Sf w (x,L))) ∧
        ∀ θ : F.Param, ∀ h∈Ioc 0 H,
          ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane) (a : Wing→ℝ→ℝ)
            (N : Wing→ℝ→ℕ) (y : Wing→ℝ→ℝ),
            let T := F.atParam θ
            let Z := gluedSelection T J (φ J) U d r h S a N
            admittedGraphs U' (φ J) r Z 4 U'.graphBound ∧
            ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N w L+1, ∀ t∈Icc (3*U.δ/4) (a w L),
                let p := point T J (φ J) w d r h (S w) i (t,L)
                p=(p.1,Z.paste U.δ w p.1 L)) ∧
              (∀ L∈Icc U.Llo U.Lhi, Z.u w 0 L=y w L) ∧
              ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a w L), ∀ i≤N w L+1,
                let q := scaledPhase T J (φ J) w d r h (S w) i
                ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
                  ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
                  ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D := by
  classical
  obtain ⟨b,Kf,box⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  let Ω' : Radii := fun j => min (Ω j) (b/4)
  have hΩ' (j : Fin 4) : 0<Ω' j ∧ Ω' j<ρ j :=
    ⟨lt_min (hΩ j).1 (by have := box.radius_pos; positivity),(min_le_left ..).trans_lt (hΩ j).2⟩
  obtain ⟨R,Rp,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,region,graphRegion,lo,hi,rhalf,h6,crit,curve,dom,win,select⟩ :=
    uniform_actual_high_glued_selection hΩ' hn F CW
  let H' := min H (U.δ/24)
  have H'p : 0<H' := lt_min Hp (by have := valid.1; positivity)
  let U' := bridgeAdmissionGeometry U (P+max B D)
  have boundPos : 0<P+max B D := by linarith only [p1,bp,le_max_left B D]
  have valid' : U'.valid := bridgeAdmissionGeometry_valid valid boundPos
  let i₀ : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i₀,Classical.choice (F.nonempty i₀)⟩
  obtain ⟨Bt,bt1,tables⟩ := A06.family_bounds F
  obtain ⟨rows,inv,weights⟩ := tables θ₀
  have probe : ((d/2,0):Plane)∈U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have da : d≤b := by
    have p := ((dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe) 0).trans_le (min_le_right ..)
    have q : d/2<b/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using p
    linarith only [q,box.radius_pos]
  refine ⟨R,Rp,H',H'p,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,valid',region,graphRegion,lo,hi,crit,
    (fun r hr L hl p hp j => (dom r hr L hl p hp j).trans_le (min_le_left ..)),win,?_⟩
  intro J hj r hr
  have r1 : r≤1 := hr.2.trans (rhalf.trans (by norm_num))
  have ν : r^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg r,pow_le_one₀ hr.1.le r1⟩
  have fields (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : r^2≤b ∧ |r^2*L|≤b := by
    have co := dom r hr L hl _ probe
    have p : r^2<b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
        using (co 2).trans_le (min_le_right (Ω 2) (b/4))
    have q : |r^2*L|<b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs]
        using (co 3).trans_le (min_le_right (Ω 3) (b/4))
    exact ⟨by linarith only [p,box.radius_pos],by linarith only [q,box.radius_pos]⟩
  have rate (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :=
    field_slice hΩ hn box (by norm_num) hj ν (fields L hl).1 (fields L hl).2
  let h := positiveSteps H'
  have hp (i : ℕ) : 0<h i := (positiveSteps_mem H'p i).1
  have hH (i : ℕ) : h i∈Ioc 0 H := ⟨hp i,(positiveSteps_mem H'p i).2.trans (min_le_left ..)⟩
  have hsmall (i : ℕ) : U.driftHi*h i*r^2<U.δ/8 := by
    rw [hi,one_mul]
    linarith only [mul_le_of_le_one_right (hp i).le ν.2,(positiveSteps_mem H'p i).2.trans (min_le_right ..),valid.1]
  choose S e a N y cert using fun i => select J hj θ₀ r hr (h i) (hH i)
  obtain ⟨u,ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : Tendsto h (u : Filter ℕ) (𝓝 0) := (positiveSteps_limit H').mono_left ul
  have flow (w : Wing) :=
    flow_bridge_of_actual_steps (T := F.atParam θ₀) (J := J) (φ := φ J) (w := w)
      (S := fun i => S i w) (e := fun i => e i w) (a := fun i => a i w) (N := fun i => N i w) (y := fun i => y i w)
      u valid region graphRegion lo hi dp hr.1 r1 bp.le (zero_le_one.trans d1) (zero_le_one.trans p1)
      (zero_le_one.trans box.bound_one) rows inv weights (F.order θ₀.1 θ₀.2)
      (fun L hl p hp => (rate L hl).bounded p (hp.trans da))
      (fun L hl p q hp hq => (rate L hl).lip p q (hp.trans da) (hq.trans da))
      (curve J hj) hp hlim hsmall (fun i => ((cert i).2 w).1) (fun i => ((cert i).2 w).2.2.2.2)
      (fun i x hx L hl => by
        have b := ((cert i).2 w).2.1 x hx L hl
        rw [gluedSelection_paste] at b
        exact b)
  choose Sf g data using flow
  let Zf : Selection := ⟨fun w x L => φ J x+r^2*Sf w (x,L),fun w x L => g w (x,L)⟩
  have eq (w : Wing) (x L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : Zf.paste U.δ w x L=g w (x,L) := by
    unfold Selection.paste
    split_ifs with hx
    · exact ((data w).2.1 (x,L) ⟨hx,hl⟩).symm
    · rfl
  refine ⟨⟨Sf,Zf,?_,fun w => ⟨(data w).1,rfl⟩⟩,?_⟩
  · constructor
    · intro w
      refine ⟨?_,?_,?_,(data w).2.2.1⟩
      · intro x hx L hl
        exact ((data w).2.1 (x,L) ⟨hx.1,hl⟩).symm
      · intro x hx L hl
        change (x,Zf.paste U.δ w x L)∈U.graphRegion
        rw [eq w x L hl,graphRegion,mem_ball_zero_iff]
        exact ((data w).2.2.2.1 x hx L hl).1.trans_lt (by linarith only [dp])
      · exact jetBounds_mono (data w).1.mixed (fun _ _ =>
          mul_le_mul_of_nonneg_right (by change B≤P+max B D; linarith only [p1,le_max_left B D]) (sq_nonneg r))
    · intro w
      dsimp only
      intro x hx L hl
      have law := (data w).2.2.2.1 x hx L hl
      have der : derivWithin (Zf.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x=
          derivWithin (fun v => g w (v,L)) (collar U.δ w ∪ bridge U.δ w) x :=
        derivWithin_congr (fun v hv => eq w v L hl) (eq w x L hl)
      change let v := parts J (r^2) (r^2*L) (x,Zf.paste U.δ w x L)
             r^2*v.2=derivWithin (Zf.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x*v.1 ∧
               U.driftLo*r^2≤v.1 ∧ v.1≤3*r^2
      dsimp only
      rw [der,eq w x L hl,lo]
      rw [show (1:ℝ)/16*r^2=r^2/16 by ring]
      exact ⟨law.2.1,law.2.2.1,law.2.2.2⟩
  intro θ h hh
  obtain ⟨S,e,a,N,y,ad,read⟩ := select J hj θ r hr h ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  exact ⟨S,e,a,N,y,ad,fun w => ⟨(read w).1,(read w).2.2⟩⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
