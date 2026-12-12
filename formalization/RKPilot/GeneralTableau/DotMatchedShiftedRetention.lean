module
public import RKPilot.GeneralTableau.DotMatchedShiftedTargets

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

open ActualInnerTube InnerProjection ActualTangent

/-- Retained trajectories from every point of the selected fundamental arc.
The base e has the inward orientation on both wings. -/
structure ShiftedLaunch {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (U : Uniform) (φ : ℝ → ℝ) (w : Wing) (d r h B σ E Kₑ K C : ℝ)
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  numeric : NumericCollarData J T U φ w d r h B S (forwardCollarBase w e)
  overlap : ∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap T J φ U w (r^2) h σ L S e
  entrance : ∀ L ∈ Icc U.Llo U.Lhi, EntranceBounds T J φ U w d (r^2) h σ L E Kₑ S
  retained : ∀ L ∈ Icc U.Llo U.Lhi, ArcRetention T J φ U w d r h L K S e

set_option maxHeartbeats 1600000 in
/-- Choose a physical room before the collar is selected. After selection,
only shrink the two parameter faces. In particular, the raw step budget
can be enlarged without requiring a graph on the wider height strip. -/
theorem shifted_retention_room {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ ε > (0:ℝ), ∀ {Ω' : Radii} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
      {R H A₀ d K₀ η Bt W κ ℓ B : ℝ}, (∀ i, 0 < Ω' i ∧ Ω' i < ρ i) →
      CollarChartBounds Ω' G F U φ R H A₀ d K₀ η Bt W →
      U.valid → U.δ ≤ 1/8 → (∀ J ∈ G, critical J U (φ J)) → 0 < R → 0 < H →
      1 ≤ A₀ → d ≤ ε → 0 < κ → 0 < ℓ → 0 < B →
      ∃ R' > (0:ℝ), ∃ H' > (0:ℝ), ∃ A ≥ A₀, ∃ E ≥ (1:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ D ≥ (1:ℝ),
      ∀ J ∈ G, ∀ (θ : F.Param) w r, r ∈ Ioc 0 R' → ∀ h ∈ Ioc 0 H',
        RawJets (F.atParam θ) J (φ J) U w d r h A E ∧ 3*(h*r^2) ≤ U.δ/8 ∧
        ∀ {S e σ}, 0 < σ →
          NumericCollarData J (F.atParam θ) U (φ J) w d r h B S (forwardCollarBase w e) →
          (∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap (F.atParam θ) J (φ J) U w (r^2) h σ L S e) →
          (∀ L ∈ Icc U.Llo U.Lhi,
            EntranceBounds (F.atParam θ) J (φ J) U w d (r^2) h σ L E ((E+3*ℓ)/κ) S) →
          ShiftedLaunch J (F.atParam θ) U (φ J) w d r h B σ E ((E+3*ℓ)/κ) K C S e ∧
          ∃ a N y, ShiftedSection (F.atParam θ) J (φ J) U w d r h K C S e a N y ∧
            ShiftedTargets (F.atParam θ) J (φ J) U w d r h D S a N := by
  obtain ⟨b,Kf,box⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  obtain ⟨δ,δp,margin,_,ψ,M,Mp,curves⟩ := InnerReference.uniform hΩ hn box
  refine ⟨δ,δp,?_⟩
  intro Ω' F U φ R H A₀ d K₀ η Bt W κ ℓ B hΩ' geo valid δ8 crit Rp Hp a01 half kp ℓp bp
  have dp := geo.field.radius_pos
  have region := geo.region
  have uδ := valid.1
  have δ1 : U.δ≤1 := δ8.trans (by norm_num)
  have W1 := geo.width
  have W0 := zero_le_one.trans W1
  have da : d≤b := by linarith only [half,margin,δp]
  have roomU : 2*U.δ<d := by linarith only [geo.room,uδ,dp]
  let A := max A₀ (2+W+M*(1+W))
  have A1 : 1≤A := a01.trans (le_max_left ..)
  have cap : M*(1+W)+1≤A := by dsimp [A]; linarith only [le_max_right A₀ (2+W+M*(1+W)),W0]
  let Rb := min R (min 1 (d/(8*(A+2))))
  have Rbp : 0<Rb := lt_min Rp (by positivity)
  have rOld {r : ℝ} (hr : r∈Ioc 0 Rb) : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have wideGeo : CollarChartBounds Ω' G F U φ Rb H A d K₀ η Bt W := {
    field := geo.field, tolerance := geo.tolerance,budget := geo.budget,width := W1,region := region,
    room := geo.room,graph := geo.graph,tables := geo.tables,detuning := geo.detuning,
    radii := fun r hr => by
      have old := geo.radii r (rOld hr)
      have r1 := (hr.2.trans (min_le_right .. : Rb≤_)).trans (min_le_left ..)
      have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
      have s := (hr.2.trans (min_le_right .. : Rb≤_)).trans (min_le_right .. : min 1 (d/(8*(A+2)))≤_)
      have z := (le_div_iff₀ (by positivity : 0<8*(A+2))).mp s
      exact ⟨old.1,by nlinarith only [z,mul_le_mul_of_nonneg_right r2 (show 0≤A+2 by linarith)],old.2.2⟩
    steps := geo.steps,physical := geo.physical }
  obtain ⟨Rs,rsp,Hs,hsp,E,E1,steps⟩ := uniform_raw_jets hΩ' hn wideGeo valid δ8 A1 Rbp Hp
  have E0 := zero_le_one.trans E1
  have Ep := zero_lt_one.trans_le E1
  let F₁ := E+3*(M*(1+W))
  have fp : 0<F₁ := by dsimp [F₁]; positivity
  let Ken := (E+3*ℓ)/κ
  have kenp : 0<Ken := by dsimp [Ken]; positivity
  let bstart := Ken+4*F₁
  let K := bstart+8*F₁
  have Kp : 0<K := by dsimp [K,bstart]; positivity
  let Z := projectionConstant E (M*(1+W)) K
  let Btan := 8*Z+4+B
  let gain := 16*(2*Z+1)
  let C := Z*(1+Btan+gain)+Btan+3*gain+Z
  have zp : 0 < Z := by dsimp [Z,projectionConstant]; positivity
  have btp : 0 < Btan := by dsimp [Btan]; positivity
  have gp : 0 < gain := by dsimp [gain]; positivity
  have cp : 0 < C := by dsimp [C]; positivity
  obtain ⟨Q,q1,amb⟩ := uniform_bridge_ambient_jets hΩ' hn wideGeo valid δ8 A1 Hp 7
  obtain ⟨Ht,htp,D,d1,targets⟩ := uniform_shifted_targets valid A1 E1 Mp W1 cp Kp q1 bp
  let R' := min (min Rs Rb) (min (1/2) (min (1/(64*K)) (min (1/(32*E))
    (min (U.δ/8) (1/(Z*(1+Btan+gain)^2))))))
  let H' := min (min Hs (min Ht (H/2))) (min (1/6) (min (U.δ/24) (1/(72*E))))
  have rp : 0<R' := by dsimp [R']; positivity
  have hp : 0<H' := by dsimp [H']; positivity
  have wr {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) : |L|≤W :=
    geo.detuning L ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  refine ⟨R',rp,H',hp,A,le_max_left ..,E,E1,K,Kp,C,cp,D,d1,?_⟩
  intro J hj θ w r hr h hh
  have rb := hr.2
  have hb := hh.2
  simp only [R',H',le_min_iff] at rb hb
  obtain ⟨⟨rRs,rRb⟩,rhalf,rK,rE,rδ,rZ⟩ := rb
  obtain ⟨⟨hHs,hHt,hH⟩,h6,hδ,hE⟩ := hb
  have r1 := rhalf.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have rv : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
  have ν1 := rv.trans r1
  have rcap : E*r^2≤1/32 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<32*E)).mp rE,mul_le_mul_of_nonneg_left rv E0]
  have small : 18*E*h ≤ 1/4 := by nlinarith only [(le_div_iff₀ (by positivity : 0<72*E)).mp hE]
  have hc : E*h≤1/32 := by linarith only [small]
  have stop : 3*(h*r^2)≤U.δ/8 := by linarith only [hδ,mul_le_of_le_one_right hh.1.le ν1]
  have kh : K*r≤1/64 := by nlinarith only [(le_div_iff₀ (by positivity : 0<64*K)).mp rK]
  have raw := steps J hj θ w r ⟨hr.1,rRs⟩ h ⟨hh.1,hHs⟩
  have ref : InnerReference.Bounds J (φ J) U.δ M :=
    InnerReference.on_selected box hj valid region (crit J hj) roomU da
      (by linarith only [half,δp]) margin δp (curves J hj).1.2 (curves J hj).2
  refine ⟨raw,stop,?_⟩
  intro S e σ sp num patches entries
  suffices kept : ∀ L ∈ Icc U.Llo U.Lhi, ArcRetention (F.atParam θ) J (φ J) U w d r h L K S e by
    have tiny : Z*r*(1+Btan+gain)^2 ≤ 1 := by
      nlinarith only [(le_div_iff₀ (by positivity : 0 < Z*(1+Btan+gain)^2)).mp rZ]
    have regular (x : ℝ) (hx : |x| < 2*U.δ) : ContDiffAt ℝ 2 (φ J) x :=
      (geo.graph J hj x (by linarith only [hx,uδ])).2.2.1.of_le (by simp)
    obtain ⟨a,N,y,sc⟩ := shifted_section_family raw ref uδ δ1 rδ W0 cap
      (fun _ hl => wr hl) Mp.le Kp.le E1 hr.1 hh.1 h6 small (kh.trans (by norm_num)) stop
      regular sp bp num.joint patches kept tiny
    have seed : ShiftedSeed (F.atParam θ) J (φ J) U w d r h A E M C K Q B S e a N y :=
      ⟨sc,num.joint,ref,raw,amb J hj θ w r ⟨hr.1,rRb⟩ rhalf h ⟨hh.1.le,hH⟩⟩
    exact ⟨⟨num,patches,entries,kept⟩,a,N,y,sc,targets seed δ1 hr.1 hh.1 r1 h6 rδ small rcap
      cap (fun _ hl => wr hl) regular hHt⟩
  intro L hl
  have tube := physical_tube_from_raw raw ref valid δ1 hr.1 hh.1 E0 Mp.le rcap hc h6 hl (wr hl) cap
  exact from_arc uδ hr.1 hh.1 sp δ1 fp.le (by dsimp [bstart]; linarith only [kenp])
    (by dsimp [bstart]; linarith only [fp]) rv kh h6 stop (patches L hl) (entries L hl) tube

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
