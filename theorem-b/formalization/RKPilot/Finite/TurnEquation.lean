module
public import RKPilot.Finite.TurnRates

/-! Existence, uniqueness and sensitivity for one full turn of the selected physical inlet. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {x η p q z t : ℝ}

theorem turn_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    0 < turnRate w η p x (6/100) ∧ turnRate w η p x (54/100) < 0 := by
  have hx := localX_mem x
  have hr := response_box w hx
  have hf := prey_box w hx
  have hu := source_box w hx
  have hd := distance_box hx
  have hw := sign_mem w
  have ht := tilt_mem w he hp hx
  have ee := slow_rat he
  have pp := p_rat hp
  have lo : response (sourceU w (localX x)) * rawNumer w η p (localX x) (6/100)
      ∈ box (1/2000) 1 := by
    rw [recenter]
    unfold leading
    flow_bound
  have hi : response (sourceU w (localX x)) * rawNumer w η p (localX x) (54/100)
      ∈ box (-1) (-1/2000) := by
    rw [recenter]
    unfold leading
    flow_bound
  norm_num [box,IntervalRat.mem_def] at lo hi
  rw [show (3:ℝ)/50 = 6/100 by norm_num] at lo
  rw [show (27:ℝ)/50 = 54/100 by norm_num] at hi
  have ha := a_mem he hp
  have hl := blend_range x lo (show (15/100 * chartAttack η p - 6/100) / 2 ∈ Icc (1/2000) 1 by
    constructor <;> linarith [ha.1,ha.2])
  have hr' := blend_range x hi (show (15/100 * chartAttack η p - 54/100) / 2 ∈ Icc (-1) (-(1/2000)) by
    constructor <;> linarith [ha.1,ha.2])
  unfold turnRate
  rw [vertical_eq,vertical_eq]
  exact ⟨div_pos (lt_of_lt_of_le (by norm_num) hl.1)
      (mul_pos (slow_pos he) (base_pos w x (by constructor <;> norm_num))),
    div_neg_of_neg_of_pos (lt_of_le_of_lt hr'.2 (by norm_num))
      (mul_pos (slow_pos he) (base_pos w x (by constructor <;> norm_num)))⟩

theorem vertical_secant (w : Wing) (η p q x z : ℝ) :
    vertical w η q x z - vertical w η p x z = η * forcing w η x z * (q - p) := by
  simp only [vertical_eq,rawNumer,tilt,forcing,chartAttack]
  ring

theorem turn_diff (w : Wing) (he : η ∈ slowBox) (p q x : ℝ)
    (hz : z ∈ band) (ht : t ∈ band) :
    turnRate w η q x t - turnRate w η p x z =
    -turnA w η p x z t * (t-z) + turnB w η x t * (q-p) := by
  have hv := base_pos w x hz
  have hw := base_pos w x ht
  have pos := slow_pos he
  have eq : vertical w η q x t = vertical w η p x t + η * forcing w η x t * (q-p) :=
    by linarith only [vertical_secant w η p q x t]
  unfold turnRate turnA turnB
  rw [eq]
  field_simp
  unfold turnDet vertical base
  ring

@[fun_prop] theorem cont_source (w : Wing) : Continuous (sourceU w) := by unfold sourceU; fun_prop
@[fun_prop] theorem cont_distance : Continuous distU := by unfold distU; fun_prop
@[fun_prop] theorem cont_prey : Continuous prey := by unfold prey; fun_prop
@[fun_prop] theorem cont_unused : Continuous unused := continuous_const.sub weight_cont
@[fun_prop] theorem cont_response_in (w : Wing) :
    Continuous (fun t => response (sourceU w (localX t))) := by
  exact ((cont_source w).comp localX_cont).div
    (continuous_const.add ((cont_source w).comp localX_cont))
    fun x => (add_pos (show 0 < b by norm_num [b]) (source_pos w (localX_mem x))).ne'
@[fun_prop] theorem cont_tilt_in (w : Wing) (η p : ℝ) :
    Continuous (fun t => tilt w η p (localX t)) := by
  unfold tilt
  exact ((continuous_const.mul (cont_distance.comp localX_cont)).div
    ((cont_source w).comp localX_cont) fun x => (source_pos w (localX_mem x)).ne').add
      continuous_const
@[fun_prop] theorem cont_active (w : Wing) : Continuous (active w) :=
  weight_cont.mul (cont_response_in w)
@[fun_prop] theorem cont_intercept (w : Wing) (η p : ℝ) :
    Continuous (intercept w η p) := by
  exact (weight_cont.mul (((cont_response_in w).mul (cont_tilt_in w η p)).mul
    (cont_prey.comp ((cont_source w).comp localX_cont)))).add (cont_unused.mul continuous_const)
@[fun_prop] theorem cont_damping (w : Wing) (η p : ℝ) :
    Continuous (damping w η p) := by
  exact (weight_cont.mul ((cont_response_in w).mul
    ((continuous_const.mul (cont_distance.comp localX_cont)).sub
      (continuous_const.mul (cont_tilt_in w η p))))).add (cont_unused.mul continuous_const)

theorem turn_field_cont (w : Wing) (he : η ∈ slowBox) (p : ℝ) :
    ContinuousOn (Function.uncurry (turnRate w η p)) (fullTurn ×ˢ band) := by
  unfold Function.uncurry turnRate
  apply ContinuousOn.div
  · unfold vertical; fun_prop
  · unfold base; fun_prop
  · exact fun t ht => (mul_pos (slow_pos he) (base_pos w t.1 ht.2)).ne'

theorem turn_normal_cont (w : Wing) (he : η ∈ slowBox) (p : ℝ) :
    ContinuousOn (fun t : ℝ × ℝ × ℝ => turnA w η p t.1 t.2.1 t.2.2)
      (fullTurn ×ˢ band ×ˢ band) := by
  unfold turnA
  apply ContinuousOn.div
  · unfold turnDet; fun_prop
  · unfold base; fun_prop
  · exact fun t ht => (mul_pos (mul_pos (slow_pos he) (base_pos w t.1 ht.2.1))
      (base_pos w t.1 ht.2.2)).ne'

theorem turn_source_cont (w : Wing) (η : ℝ) :
    ContinuousOn (Function.uncurry (turnB w η)) (fullTurn ×ˢ band) := by
  unfold Function.uncurry turnB
  apply ContinuousOn.div
  · have h : Continuous (fun t : ℝ × ℝ => response (sourceU w (localX t.1))) :=
      (cont_response_in w).comp continuous_fst
    unfold forcing
    fun_prop
  · unfold base; fun_prop
  · exact fun t ht => (base_pos w t.1 ht.2).ne'

def turn (w : Wing) (he : η ∈ slowBox) :
    SecantODE (-1) 1 (1/20) (11/20) pBox where
  F := turnRate w η
  A := turnA w η
  B := turnB w η
  field := fun p _ => turn_field_cont w he p
  normal := fun p _ => turn_normal_cont w he p
  source := turn_source_cont w η
  diff := fun p _ q _ x _ _ hz _ ht => turn_diff w he p q x hz ht

structure InletArc (w : Wing) (η p : ℝ) (v : ℝ → ℝ) : Prop where
  sol : Solves (-1) 1 (turnRate w η p) v
  maps : MapsTo v fullTurn band
  periodic : v (-1) = v 1

theorem inlet_arc (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ v, InletArc w η p v ∧ MapsTo v fullTurn inside := by
  obtain ⟨_,hk⟩ := (turn w he).lipschitz hp
  obtain ⟨v,hv,mv,per⟩ := periodic_strip (a:=-1) (b:=1) (l:=6/100) (r:=54/100)
    (by norm_num) (by norm_num) ((turn_field_cont w he p).mono (prod_mono_right inside_band))
    (fun x hx => (hk x hx).mono inside_band) (fun x _ => turn_faces w he hp x)
  exact ⟨v,⟨hv,mv.mono_right inside_band,per⟩,mv⟩

theorem InletArc.distance {v v' : ℝ → ℝ} (hv : InletArc w η p v) (hv' : InletArc w η q v')
    (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox) :
    ∀ x ∈ fullTurn, dist (v' x) (v x) ≤ 1/200 * dist q p :=
  (turn w he).periodic_dist hp hq (by norm_num) hv.sol hv.maps hv.periodic
    hv'.sol hv'.maps hv'.periodic (fun x _ _ hz _ ht => turn_margin w he hp x hz ht)

theorem InletArc.unique {v v' : ℝ → ℝ} (hv : InletArc w η p v) (hv' : InletArc w η p v')
    (he : η ∈ slowBox) (hp : p ∈ pBox) : EqOn v' v fullTurn := by
  intro x hx
  simpa using hv.distance hv' he hp hp x hx

def incident (w : Wing) (η p : ℝ) : ℝ → ℝ :=
  Classical.epsilon (fun v => InletArc w η p v ∧ MapsTo v fullTurn inside)

theorem incident_spec (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    InletArc w η p (incident w η p) ∧ MapsTo (incident w η p) fullTurn inside :=
  Classical.epsilon_spec (inlet_arc w he hp)

theorem incident_lipschitz (w : Wing) (he : η ∈ slowBox) {x : ℝ} (hx : x ∈ fullTurn) :
    LipschitzOnWith (1/200) (fun p => incident w η p x) pBox := by
  refine LipschitzOnWith.of_dist_le_mul fun q hq p hp => ?_
  simpa using (incident_spec w he hp).1.distance (incident_spec w he hq).1 he hp hq x hx

theorem incident_arc (w : Wing) (he : η ∈ slowBox) : GraphArc (turn w he) (incident w η) where
  span := by norm_num
  sol := fun _ hp => (incident_spec w he hp).1.sol
  maps := fun _ hp => (incident_spec w he hp).1.maps
  joint := continuousOn_prod_of_continuousOn_lipschitzOnWith _ (1/200)
    (fun _ hp => (incident_spec w he hp).1.sol.cont)
    (fun _ hx => incident_lipschitz w he hx)

theorem incident_column (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ s, IsColumn (turn w he) (incident w η) p s ∧
      ∀ x ∈ fullTurn, |s ⟨p,hp⟩ x| ≤ 1/200 := by
  obtain ⟨s,hs,per⟩ := (incident_arc w he).periodic_column hp
    (fun _ hq => (incident_spec w he hq).1.periodic)
    (fun x _ _ hz _ ht => (turn_margin w he hp x hz ht).1)
  refine ⟨s,hs,periodic_column_bound (by norm_num) (hs.sol ⟨p,hp⟩) (per _) ?_⟩
  intro t ht
  have h := (incident_spec w he hp).1.maps ht
  exact turn_margin w he hp t h h

end
end RKPilot.Physical.Finite
