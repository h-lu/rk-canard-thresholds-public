module
public import RKPilot.Finite.CircleSmooth
public import RKPilot.Finite.ScalarLocal

/-! The inlet as a smooth periodic boundary value problem. Its scalar return has a strict contraction estimate in the full physical band. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Shooting
open Operator
variable {w : Wing} {η p z u v x : ℝ}

abbrev Shot := Plane × ℝ

def coord (t : ℝ) := -1 + 2*t
def clock (x : ℝ) := (x+1)/2
def system (w : Wing) (a : Shot × ℝ × ℝ) :=
  2*turnRate w a.1.1.1 a.1.1.2 (coord a.2.1) a.2.2

theorem coord_maps : MapsTo coord (Icc 0 1) fullTurn := by
  intro t ht
  unfold coord
  constructor <;> linarith [ht.1,ht.2]

theorem clock_maps : MapsTo clock fullTurn (Icc 0 1) := by
  intro t ht
  unfold clock
  constructor <;> linarith [ht.1,ht.2]

theorem rescale (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    Sol (system w) Prod.snd ((η,p),incident w η p (-1)) (incident w η p ∘ coord) := by
  refine ⟨by simp [coord],?_⟩
  intro t ht
  have d : HasDerivAt coord 2 t := by
    simpa only [mul_one,coord] using! ((hasDerivAt_id' t).const_mul 2).const_add (-1)
  exact ((incident_spec w he hp).1.sol _ (coord_maps ht)).scomp t d.hasDerivWithinAt coord_maps

theorem restore {g : ℝ → ℝ} (h : Sol (system w) Prod.snd ((η,p),z) g)
    (m : MapsTo g (Icc 0 1) band) (a : g 1 = z) :
    InletArc w η p (g ∘ clock) := by
  refine ⟨?_,m.comp clock_maps,?_⟩
  · intro t ht
    have d : HasDerivAt clock (1/2) t := ((hasDerivAt_id' t).add_const 1).div_const 2
    have v := (h.2 _ (clock_maps ht)).comp t d.hasDerivWithinAt clock_maps
    unfold system at v
    rw [show coord (clock t) = t by unfold coord clock; ring,
        show ∀ r : ℝ, 2*r*(1/2) = r from fun r => by ring] at v
    exact v
  change g (clock (-1)) = g (clock 1)
  rw [show clock (-1) = 0 by norm_num [clock],show clock 1 = 1 by norm_num [clock],a]
  exact h.1

theorem system_smooth (w : Wing) (he : η ∈ slowBox) (z t : ℝ) (hu : u ∈ band) :
    ContDiffAt ℝ 2 (system w) (((η,p),z),t,u) := by
  let f := fun a : Shot × ℝ × ℝ => (a.1.1.1,a.1.1.2,coord a.2.1,a.2.2)
  have c : ContDiff ℝ 2 f := by unfold f coord; fun_prop
  have a := ((Circle.velocity_smooth w).comp c).contDiffAt (x := (((η,p),z),t,u))
  exact contDiffAt_const.mul (a.snd.div a.fst
    (mul_pos (slow_pos he) (base_pos w (coord t) hu)).ne')

theorem rate_lower (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ)
    (hu : u ∈ band) (hv : v ∈ band) : 1 ≤ turnA w η p x u v := by
  have m := mul_le_mul (mul_le_mul he.2 (base_mem w x hu).2
    (base_pos w x hu).le (by norm_num)) (base_mem w x hv).2 (base_pos w x hv).le
      (by norm_num)
  apply (le_div_iff₀ (mul_pos (mul_pos (slow_pos he) (base_pos w x hu)) (base_pos w x hv))).mpr
  linarith only [m,det_pos w he hp x]

theorem return_bound (he : η ∈ slowBox) (hp : p ∈ pBox)
    {g h : ℝ → ℝ} (a : Sol (system w) Prod.snd ((η,p),u) g)
    (b : Sol (system w) Prod.snd ((η,p),v) h)
    (ag : MapsTo g (Icc 0 1) band) (bh : MapsTo h (Icc 0 1) band) (lt : u < v) :
    h 1-g 1 ≤ (v-u)/2 := by
  let D := fun t => system w (((η,p),v),t,h t)-system w (((η,p),u),t,g t)
  have s : Solves 0 1 (fun t _ => D t) (fun t => h t-g t) :=
    fun t ht => (b.2 t ht).sub (a.2 t ht)
  let r := fun t : ℝ => (1-t/2)*(v-u)
  have d (t : ℝ) (_ : t ∈ Icc 0 1) :
      HasDerivWithinAt r (-(1/2)*(v-u)) (Icc 0 1) t :=
    ((((hasDerivAt_id' t).div_const 2).const_sub 1).mul_const (v-u)).hasDerivWithinAt
  have c : h 0-g 0 ≤ r 0 := by rw [a.1,b.1]; simp [r]
  have face (t : ℝ) (ht : t ∈ Ico 0 1) (e : h t-g t = r t) :
      D t < -(1/2)*(v-u) := by
    have i := Ico_subset_Icc_self ht
    have f := turn_diff w he p p (coord t) (ag i) (bh i)
    rw [sub_self,mul_zero,add_zero] at f
    have j := rate_lower w he hp (coord t) (ag i) (bh i)
    have l : (v-u)/2 < h t-g t := by
      rw [e]; unfold r
      nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr lt)]
    unfold D system
    linarith only [f,l,lt,mul_le_mul_of_nonneg_right j (by linarith only [l,lt] : 0 ≤ h t-g t)]
  have bound := s.upper d c face 1 (by constructor <;> norm_num)
  unfold r at bound
  linarith only [bound]

end Shooting

end
end RKPilot.Physical.Finite
