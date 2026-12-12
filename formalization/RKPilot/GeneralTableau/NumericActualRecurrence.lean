module
public import RKPilot.GeneralTableau.NumericWingRates

/-! Discharge the endpoint-aligned normal equation on actual stopped
RK cells of the same selected pair. The coefficient at each node
is a real vertical secant on the two original-field states there. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

def normalLoss (U : Uniform) (Kf K : ℝ) : ℝ := 12*responseLoss U Kf+5*K
def normalUpper (U : Uniform) (K : ℝ) : ℝ := K+16*K*pointSizeBudget U K

def comparisonScale (B K D P : ℝ) : ℝ :=
  cellScaleBudget B K D P+(1+K+D*P+8*K*P)

theorem comparisonScale_ge {B K D P : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K)
    (D0 : 0 ≤ D) (P0 : 0 ≤ P) :
    1 ≤ comparisonScale B K D P ∧ cellScaleBudget B K D P ≤ comparisonScale B K D P ∧
      K+D*P ≤ comparisonScale B K D P ∧ 8*K*P ≤ comparisonScale B K D P := by
  have c0 : 0 ≤ cellScaleBudget B K D P := by unfold cellScaleBudget physicalTravelBudget; positivity
  unfold comparisonScale
  have p : 0 ≤ D*P := by positivity
  have q : 0 ≤ 8*K*P := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem trapezoidBudget_mono {B D S T : ℝ} (B0 : 0 ≤ B) (D0 : 0 ≤ D)
    (S0 : 0 ≤ S) (st : S ≤ T) :
    trapezoidBudget B S D ≤ trapezoidBudget B T D := by
  have T0 := S0.trans st
  unfold trapezoidBudget
  gcongr

/-- Secant in the real dependent variable on a fixed spatial slice,
with the exact f and g remainders included. -/
theorem actual_vertical_secants {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {w : Wing} {a r L K z m f : ℝ} (box : FieldBox Ω ρ G a K (1/128))
    (hj : J ∈ G) (rp : 0 < r)
    (hm : (z,m) ∈ scaledBox w r L a) (hf : (z,f) ∈ scaledBox w r L a) :
    |(scaledRates J w r L (z,m)).1-(scaledRates J w r L (z,f)).1+(m-f)| ≤ (1/128:ℝ)*|m-f| ∧
      |(scaledRates J w r L (z,m)).2-(scaledRates J w r L (z,f)).2| ≤ r*K*|m-f| := by
  let x := outward w*(r*z)
  let q := fun u : ℝ => ((x,r^2*u):Plane)
  let F := fun u : ℝ => parts J (r^2) (r^2*L) (q u)
  have inside (u : ℝ) (hu : (z,u) ∈ scaledBox w r L a) : ‖coords (q u) (r^2) (r^2*L)‖ ≤ a := by
    change ‖scaledState w r L (z,u)‖ ≤ a/2 at hu
    rw [scaledState_apply,physicalChart_apply] at hu
    have e := norm_prod_le_iff.mp hu
    exact coords_le (e.1.trans (by linarith only [box.radius_pos]))
      ((norm_fst_le ((r^2,r^2*L):Plane)).trans (e.2.trans (by linarith only [box.radius_pos])))
      ((norm_snd_le ((r^2,r^2*L):Plane)).trans (e.2.trans (by linarith only [box.radius_pos])))
  have diff : ‖coords (q m) (r^2) (r^2*L)-coords (q f) (r^2) (r^2*L)‖ ≤ r^2*|m-f| := by
    rw [coords_sub,sub_self,sub_self]
    apply coords_le
    · change max |x-x| |r^2*m-r^2*f| ≤ _
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    · simp; positivity
    · simp; positivity
  have K0 := zero_le_one.trans box.bound_one
  have h := (box.transverse J hj (q m) (q f) (r^2) (r^2) (r^2*L) (r^2*L) rfl
    (inside m hm) (inside f hf)).trans (mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 1/128))
  have h' := (norm_snd_le _).trans ((box.lipschitz J hj (q m) (q f) (r^2) (r^2) (r^2*L) (r^2*L)
    (inside m hm) (inside f hf)).trans (mul_le_mul_of_nonneg_left diff K0))
  have rate (u : ℝ) : scaledRates J w r L (z,u) = ((F u).1/r^2,outward w*(F u).2/r) := by
    rw [scaledRates,rateRead_apply,scaledState_apply,physicalChart_apply,physicalRates]
  rw [rate m,rate f]
  refine ⟨?_,?_⟩
  · rw [show (F m).1/r^2-(F f).1/r^2+(m-f) =
      (r^2*m+(F m).1-(r^2*f+(F f).1))/r^2 by field_simp [rp.ne']; ring,
      abs_div,abs_of_nonneg (sq_nonneg r),div_le_iff₀ (sq_pos_of_pos rp)]
    exact h.trans_eq (by ring)
  · rw [show outward w*(F m).2/r-outward w*(F f).2/r = outward w*((F m).2-(F f).2)/r by ring,
      abs_div,abs_of_pos rp,abs_mul,outward_abs,one_mul,div_le_iff₀ rp]
    exact h'.trans_eq (by ring)

/-- A normal column for each fixed node, including coincident graph
heights. It is independent of the number of cells used to reach the
node. -/
theorem actual_normal_columns {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {a K d r L Kf : ℝ} {m f p : ℝ → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (Kf0 : 0 ≤ Kf)
    (bm : ScaledReadingBounds J φ U w a d r L K m)
    (bf : ScaledReadingBounds J φ U w a d r L K f)
    (tangent : ∀ z ∈ innerInterval U r,
      (scaledRates J w r L (z,f z)).2 = p z*(scaledRates J w r L (z,f z)).1)
    (slope : ∀ z ∈ innerInterval U r, |p z| ≤ 8*K*pointSizeBudget U K*(1+z) ∧
      z/1152-2*(3*responseLoss U Kf+K)*r ≤ p z) :
    ∃ v : ℝ → ℝ, ∀ z ∈ innerInterval U r,
      (scaledRates J w r L (z,m z)).2-p z*(scaledRates J w r L (z,m z)).1 = v z*(m z-f z) ∧
      z/2304-normalLoss U Kf K*r ≤ v z ∧ |v z| ≤ normalUpper U K*(1+z) := by
  classical
  have K0 := zero_le_one.trans box.bound_one
  have E0 : 0 ≤ responseLoss U Kf := by unfold responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have ex (z : ℝ) (hz : z ∈ innerInterval U r) :
      ∃ v, (scaledRates J w r L (z,m z)).2-p z*(scaledRates J w r L (z,m z)).1 = v*(m z-f z) ∧
        z/2304-normalLoss U Kf K*r ≤ v ∧ |v| ≤ normalUpper U K*(1+z) := by
    obtain ⟨fast,slow⟩ := actual_vertical_secants box hj rp (bm.box z hz) (bf.box z hz)
    obtain ⟨v,e,l,b⟩ := same_abscissa_normal rp r1 hz.1 K0 E0 fast slow (tangent z hz) (slope z hz).2
    refine ⟨v,e,l,b.trans ?_⟩
    unfold normalUpper
    nlinarith only [(slope z hz).1,mul_le_mul_of_nonneg_right r1 K0,mul_nonneg K0 hz.1]
  let v := fun z => if hz : z ∈ innerInterval U r then (ex z hz).choose else 0
  refine ⟨v,fun z hz => ?_⟩
  simpa only [v,dite_eq_left hz] using (ex z hz).choose_spec

/-- The exact endpoint-aligned residual, evaluated on the same numerical
and continuous heights and the same physical tableau cell. -/
def realCellDefect (V : Plane → Plane) (m f p a : ℝ → ℝ) (H t s : ℝ) : ℝ :=
  let A₀ := (V (t,m t)).1
  let A₁ := (V (s,m s)).1
  let Ex := s-t-H/2*(A₀+A₁)
  let Ey := m s-m t-H/2*((V (t,m t)).2+(V (s,m s)).2)
  let Ef := f s-f t-(s-t)/2*(p t+p s)
  alignedDefect H (a t) A₀ A₁ (p t) (p s) Ex Ey Ef

/-- One actual comparison cell. The two graph arguments are the same
inner endpoint and the same outer endpoint of the real stopped chain.
The coefficient and residual are exactly the ones in the recurrence. -/
theorem actual_aligned_cell {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {T : Table n} {U : Uniform} {w : Wing} {a K D d r L h B Kf t s : ℝ} {m f p v : ℝ → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G)
    (rp : 0 < r) (r1 : r ≤ 1) (dp : 0 < d) (da : d ≤ a/2) (ep : r^2 ≤ a/2) (lp : |r^2*L| ≤ a/2)
    (B0 : 0 ≤ B) (D0 : 0 ≤ D) (Kf0 : 0 ≤ Kf) (small : StepSmall B K h)
    (normalSmall : h*normalUpper U K*(1+U.δ/2) ≤ 1)
    (row : A06.RowBound T.1 B) (ord : orderTwo T) (wt : ∑ i, |T.2.1 i| ≤ B)
    (jets : ScaledFieldJets J w r L a K D)
    (bm : ScaledReadingBounds J φ U w a d r L K m)
    (bf : ScaledReadingBounds J φ U w a d r L K f)
    (flow : ∀ z ∈ innerInterval U r,
      HasDerivWithinAt f (p z) (innerInterval U r) z ∧
      (scaledRates J w r L (z,f z)).2 = p z*(scaledRates J w r L (z,f z)).1 ∧
      (1/8:ℝ) ≤ (scaledRates J w r L (z,f z)).1 ∧ |p z| ≤ 8*K*pointSizeBudget U K*(1+z))
    (columns : ∀ z ∈ innerInterval U r,
      (scaledRates J w r L (z,m z)).2-p z*(scaledRates J w r L (z,m z)).1 = v z*(m z-f z) ∧
      z/2304-normalLoss U Kf K*r ≤ v z ∧ |v z| ≤ normalUpper U K*(1+z))
    (ht : t ∈ innerInterval U r) (hs : s ∈ innerInterval U r)
    (mesh : s-t ∈ Icc (h*r/8) (3*(h*r)))
    (br : branch T (vector J (r^2) (r^2*L)) (ball 0 d) (outward w) h
      (physicalChart w r (t,m t)) (physicalChart w r (s,m s))) :
    let H := h*r
    let M := alignedFactor H (v t) (v s)
    let ρ := realCellDefect (scaledRates J w r L) m f p v H t s
    let Uc := comparisonScale B K D (pointSizeBudget U K)*(1+s)
    m t-f t = M*(m s-f s)+ρ ∧ 0 < M ∧
      Real.log M ≤ -(1/4608:ℝ)*H*s+(3*normalLoss U Kf K/2)*H ∧
      |ρ| ≤ chordResidualBudget B Uc D*H^3 := by
  dsimp only
  let P := pointSizeBudget U K
  let C := comparisonScale B K D P
  let Uc := C*(1+s)
  let Um := cellScaleBudget B K D P*(1+s)
  let H := h*r
  let V := scaledRates J w r L
  have hp := small.positive
  have Hp : 0 < H := by dsimp [H]; positivity
  have K0 := zero_le_one.trans box.bound_one
  have P0 : 0 ≤ P := by dsimp [P,pointSizeBudget,pointTubeBudget,detuningWidth]; positivity
  have ⟨C1,Cm,Cd,Cp⟩ := comparisonScale_ge B0 K0 D0 P0
  have tc : t ≤ s := by linarith only [mesh.1,Hp]
  have Uc1 : 1 ≤ Uc := by
    have b := mul_le_mul C1 (show (1:ℝ) ≤ 1+s by linarith only [hs.1]) zero_le_one (by linarith only [C1] : 0 ≤ C)
    simpa only [mul_one] using b
  have Uc0 := zero_le_one.trans Uc1
  have Um0 : 0 ≤ Um := by dsimp [Um,cellScaleBudget,physicalTravelBudget]; have := hs.1; positivity
  have UmUc : Um ≤ Uc := mul_le_mul_of_nonneg_right Cm (by have := hs.1; positivity)
  have sub : Icc t s ⊆ innerInterval U r := Icc_subset_Icc ht.1 hs.2
  have sp (z : ℝ) (hz : z ∈ Icc t s) : |p z| ≤ Uc := by
    have e := (flow z (sub hz)).2.2.2
    have a := mul_le_mul Cp (show 1+z ≤ 1+s by linarith only [hz.2])
      (by have := (sub hz).1; positivity) (by linarith only [C1])
    exact e.trans a
  have fs (z : ℝ) (hz : z ∈ Icc t s) :
      ‖scaledState w r L (z,f z)‖ ≤ r*(P*(1+s)) :=
    (bf.size z (sub hz)).trans (by gcongr; exact hz.2)
  have db : ‖scaledColumn J w r (scaledState w r L (t,f t))‖ ≤ Uc := by
    refine (jets.bound _ (bf.box t ht)).trans ?_
    have e := (div_le_iff₀ rp).mpr ((mul_le_mul_of_nonneg_left (fs t ⟨le_rfl,tc⟩) D0).trans_eq
      (by ring : D*(r*(P*(1+s))) = D*P*(1+s)*r))
    have b := mul_le_mul_of_nonneg_right Cd (show 0 ≤ 1+s by have := hs.1; positivity)
    nlinarith only [e,b,mul_nonneg K0 hs.1]
  have fl := flow_chord_trapezoid tc Uc1 D0
    (fun z hz => ((flow z (sub hz)).1).mono sub) sp
    (fun z hz => (flow z (sub hz)).2.2.1) (fun z hz => (flow z (sub hz)).2.1)
    (fun z hz u hu => (scaled_lip_on_small_box rp D0 (by have := hs.1; positivity) jets
      (bf.box u (sub hu)) (bf.box z (sub hz)) (fs u hu) (fs z hz)).trans (by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have b := mul_le_mul_of_nonneg_right Cd (show 0 ≤ 1+s by have := hs.1; positivity)
        nlinarith only [b,mul_nonneg K0 hs.1]))
    db (fun z hz => jets.taylor _ (bf.box t ht) _ (bf.box z (sub hz)))
  let q₀ := physicalChart w r (t,m t)
  let q₁ := physicalChart w r (s,m s)
  have ms : ‖((q₀,(r^2,r^2*L)):Plane × Plane)‖ ≤ r*(P*(1+s)) := by
    rw [← scaledState_apply]
    exact (bm.size t ht).trans (by gcongr)
  have fast : |(parts J (r^2) (r^2*L) q₀).1| ≤ 4*r^2 := by
    have e := bm.fast t ht
    rw [scaledRates,rateRead_apply,scaledState_apply] at e
    change (parts J (r^2) (r^2*L) q₀).1/r^2 ∈ Icc (1/16:ℝ) 4 at e
    have fp : 0 ≤ (parts J (r^2) (r^2*L) q₀).1 :=
      (by simp : 0 ≤ (0:ℝ)*r^2).trans ((le_div_iff₀ (sq_pos_of_pos rp)).mp
        ((by norm_num : (0:ℝ)≤1/16).trans e.1))
    rw [abs_of_nonneg fp]
    exact (div_le_iff₀ (sq_pos_of_pos rp)).mp e.2
  have rk := actual_scaled_rk_defect box hΩ hn hj rp r1 B0 D0 P0 hs.1 small da ep lp
    ((bm.room t ht).trans (by linarith)) ((bm.room s hs).trans (by linarith))
    ms fast row ord wt br jets
  change ‖innerRead w r q₁-innerRead w r q₀-(H/2) • (V (innerRead w r q₀)+V (innerRead w r q₁))‖ ≤ _ ∧
    ‖V (innerRead w r q₁)-V (innerRead w r q₀)‖ ≤ _ at rk
  rw [show innerRead w r q₀ = (t,m t) from inner_physical w rp _,show innerRead w r q₁ = (s,m s) from inner_physical w rp _] at rk
  have Rk : ‖((s,m s):Plane)-(t,m t)-(H/2) • (V (t,m t)+V (s,m s))‖ ≤ trapezoidBudget B Uc D*H^3 :=
    rk.1.trans (mul_le_mul_of_nonneg_right (trapezoidBudget_mono B0 D0 Um0 UmUc) (pow_nonneg Hp.le 3))
  have Speed : |(V (s,m s)).1-(V (t,m t)).1| ≤ (Uc^2+D*Uc^2)*H :=
    ((norm_fst_le _).trans rk.2).trans (by gcongr)
  have smallAt (z : ℝ) (hz : z ∈ innerInterval U r) : |H*v z/2| ≤ 1/2 := by
    have up := (columns z hz).2.2
    have N0 : 0 ≤ normalUpper U K := by unfold normalUpper; positivity
    have b : r*(1+z) ≤ 1+U.δ/2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2*r)).mp hz.2
      nlinarith only [h,r1]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos Hp]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have e := mul_le_mul_of_nonneg_left up Hp.le
    have q := mul_le_mul_of_nonneg_left b (mul_nonneg hp.le N0)
    dsimp [H] at e
    nlinarith only [e,q,normalSmall]
  have loss0 : 0 ≤ normalLoss U Kf K := by
    unfold normalLoss responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have low₀ : -normalLoss U Kf K*r ≤ v t := by
    linarith only [(columns t ht).2.1,ht.1]
  have ⟨den,pos,damp⟩ := aligned_factor_damping (z := s) (k := (1/2304:ℝ)) Hp rp r1 loss0
    (smallAt t ht) (smallAt s hs) low₀ (by simpa [div_eq_mul_inv,mul_comm] using (columns s hs).2.1)
  have eq := aligned_cell (t := t) (s := s) (H := H) (columns t ht).1 (columns s hs).1
    (ne_of_gt (by linarith only [den] : 0 < 1+H*v t/2))
  refine ⟨eq,pos,by norm_num only [show (1/2304:ℝ)/2 = 1/4608 by norm_num] at damp; exact damp,?_⟩
  unfold realCellDefect
  apply aligned_defect_bound Hp.le B0 Uc0 D0 den ⟨by linarith only [mesh.1,Hp],mesh.2⟩
    ((norm_fst_le _).trans Rk) ((norm_snd_le _).trans Rk) fl.2 Speed
    ⟨sp t ⟨le_rfl,tc⟩,sp s ⟨tc,le_rfl⟩⟩ fl.1

end
end RKPilot.SmallStep.CompactFold.NumericRoot
