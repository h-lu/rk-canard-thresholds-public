module
public import RKPilot.GeneralTableau.FlowWingJets
public import Mathlib.Analysis.SpecificLimits.Basic
import all RKPilot.GeneralTableau.Field

/-! Both actual continuous inner wings on the original normalized
compact class, with one choice made for each J and positive r before
the method and its independent positive h are varied. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning ReferenceJets
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

def positiveSteps (H : ℝ) (i : ℕ) : ℝ := H/((i:ℝ)+1)

theorem positiveSteps_mem {H : ℝ} (Hp : 0 < H) (i : ℕ) : positiveSteps H i ∈ Ioc 0 H :=
  ⟨by unfold positiveSteps; positivity,by
    unfold positiveSteps
    apply div_le_self Hp.le
    linarith only [Nat.cast_nonneg (α := ℝ) i]⟩

theorem positiveSteps_limit (H : ℝ) : Tendsto (positiveSteps H) atTop (𝓝 0) := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul H
  unfold positiveSteps
  simpa only [mul_div,mul_one,mul_zero] using t

/-- The actual approximating RK witnesses. For a fixed radius there is
one common ultrafilter of positive steps for both wings and for every
detuning. In particular the starting height at δ/2 is the limit of
the physical collar readings, not an imposed root or matching value. -/
structure SelectedFlowLimit {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ) (Y : Wing → Plane → ℝ) : Prop where
  construction : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    ∃ (S : ℕ → Wing → Plane → ℝ) (e : ℕ → Wing → Plane ≃ₜ Plane)
      (a : ℕ → Wing → ℝ → ℝ) (N : ℕ → Wing → ℝ → ℕ) (y : ℕ → Wing → ℝ → ℝ),
      (∀ i w, GluedWing T J φ U w d r (positiveSteps H i) C ℓ B Bₗₗ Bₘ Bᵥ KΓ
        (S i w) (e i w) (a i w) (N i w) (y i w)) ∧
      ∀ w, let f := fun i => innerHeight (gluedSelection T J φ U d r (positiveSteps H i) (S i) (a i) (N i)) U w r
        JetLimit u U r f (Y w) ∧
        JetLimit u U r (fun i => centeredHeight J φ w r (f i)) (centeredHeight J φ w r (Y w)) ∧
        ∀ L ∈ Icc U.Llo U.Lhi,
          Tendsto (fun i => φ (outward w*(U.δ/2))+r^2*S i w (outward w*(U.δ/2),L))
            (u : Filter ℕ) (𝓝 (Y w (U.δ/(2*r),L)))
  wings : ∀ w, InnerFlowWing J φ U w d r (Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r)) B Bₗₗ (Y w)
  spatial : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)), ∀ z' ∈ Icc 0 (U.δ/(2*r)),
    |dividedReading φ w r (Y w) (z',L)-dividedReading φ w r (Y w) (z,L)| ≤ C*r*|z'-z|
  detuning : ∀ w p, p ∈ innerDomain U r →
    |fderivWithin ℝ (Y w) (innerDomain U r) p (0,1)| ≤
      (B+(Bᵥ+KΓ+Bₗₗ+2*Bₘ+2*KΓ/(U.Lhi-U.Llo))*p.1)*r^3

set_option maxHeartbeats 1200000 in
/-- On one fixed class-uniform rectangle of independent positive radii
and steps, construct the continuous inner pair, and keep the actual
numerical stopped matching interface on the same U, φ and stage ball.
The table used to take the zero-step limit is fixed once, independently
of both J and the table later used for the numerical comparison. -/
theorem uniform_inner_flow_pair {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ Y : Wing → Plane → ℝ,
        SelectedFlowLimit (F.atParam θ₀) J (φ J) U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Y ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let M := gluedSelection T J (φ J) U d r h S a N
            ∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                  ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j := by
  classical
  obtain ⟨a₀,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  have a₀p := box.radius_pos
  let Ω' : Radii := fun i => min (Ω i) (a₀/4)
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity), (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,
      valid,region,crit,win,dom,sel⟩ := uniform_actual_glued_wings smaller hn F CW A₀ ℓ₀
  let i₀ : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i₀,Classical.choice (F.nonempty i₀)⟩
  let T := F.atParam θ₀
  let R' := min R 1
  have R'p : 0 < R' := lt_min Rp zero_lt_one
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith, by simpa using dp⟩
  have half : d/2 < a₀/4 := by
    have co := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (co.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < a₀/4)
  have da : d ≤ a₀ := by linarith only [half,box.radius_pos]
  obtain ⟨T₀,t1,tables⟩ := A06.family_bounds F
  obtain ⟨row,inv,wt⟩ := tables θ₀
  refine ⟨R',R'p,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,θ₀,
    valid,region,crit,(fun J hj r hr => win J hj r (radius hr)),
    (fun r hr L hl p hp i => (dom r (radius hr) L hl p hp i).trans_le (min_le_left ..)),?_⟩
  intro J hj r hr
  have rp : 0 < r := hr.1
  have kg0 : 0 ≤ KΓ := zero_le_one.trans kg
  have δp := valid.1
  have r1 : r ≤ 1 := hr.2.trans (min_le_right ..)
  have ν1 : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]⟩
  have fields (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : r^2 ≤ a₀ ∧ |r^2*L| ≤ a₀ := by
    have p := dom r (radius hr) L hl _ probe
    have v : r^2 < a₀/4 := by
      have b := (p 2).trans_le (min_le_right (Ω 2) (a₀/4))
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using b
    have l : |r^2*L| < a₀/4 := by
      have b := (p 3).trans_le (min_le_right (Ω 3) (a₀/4))
      simpa [coords,Complex.norm_real,Real.norm_eq_abs] using b
    exact ⟨by linarith only [v,box.radius_pos],by linarith only [l,box.radius_pos]⟩
  have rate (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :=
    field_slice hΩ hn box (by norm_num) hj ν1 (fields L hl).1 (fields L hl).2
  have data (i : ℕ) := sel J hj θ₀ r (radius hr) (positiveSteps H i) (positiveSteps_mem Hp i)
  choose S e a N y spec using data
  obtain ⟨u,ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim := (positiveSteps_limit H).mono_left ul
  have k1 : 0 ≤ Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r) := by positivity
  have wing (w : Wing) := limit_of_glued_wing (T := T) (J := J) (φ := φ J) (h := positiveSteps H)
    u w valid region dp hr.1 (fun i => (positiveSteps_mem Hp i).1) hlim k1 t1 box.bound_one
    (F.order θ₀.1 θ₀.2) row inv wt
    (fun L hl p hp => (rate L hl).bounded p (hp.trans da))
    (fun L hl p q hp hq => (rate L hl).lip p q (hp.trans da) (hq.trans da))
    (fun i => (spec i w).1)
  choose Y trueFlow yLimit wLimit using wing
  have bounds (w : Wing) := trueFlow w
  refine ⟨Y,⟨⟨u,ul,S,e,a,N,y,(fun i w => (spec i w).1),?_⟩,
    bounds,?_,?_⟩,?_⟩
  · intro w
    refine ⟨yLimit w,wLimit w,?_⟩
    intro L hl
    have cancel : r*(U.δ/(2*r)) = U.δ/2 := by field_simp [hr.1.ne']
    have t := (yLimit w).value (U.δ/(2*r),L) ⟨⟨by positivity,le_rfl⟩,hl⟩
    apply t.congr'
    apply Eventually.of_forall
    intro i
    dsimp only
    rw [innerHeight_glued]
    change gluedHeight T J (φ J) U w d r (positiveSteps H i) (S i w) (a i w) (N i w)
      (r*(U.δ/(2*r)),L) = _
    rw [cancel]
    simp [gluedHeight,collarHeight,base]
  · intro w
    exact limit_divided_secants (yLimit w) (fun i L hl z hz z' hz' =>
      glued_divided_secants w (spec i w).1 valid hr.1 cp.le hl hz hz')
  · intro w p hp
    have k : Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r) ≤ (Bᵥ+KΓ+Bₗₗ+2*Bₘ)*r := by
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.1.le r1) (zero_le_one.trans kg)]
    have g := flow_column_growth (trueFlow w) valid hr.1 k ((spec 0 w).1.hessian.reference)
    exact g p hp
  · intro θ h hh
    obtain ⟨S',e',a',N',y',g⟩ := sel J hj θ r (radius hr) h hh
    refine ⟨S',e',a',N',y',fun w => ⟨(g w).1,?_⟩⟩
    intro L hl v hv
    obtain ⟨k,_,z,actual⟩ := paper_stopped_chain w (g w).1 valid hr.1 hl hv
    exact ⟨k,z,actual,fun _ _ c' => actual.unique hr.1 c'⟩

end
end RKPilot.SmallStep.CompactFold.FlowLimit
