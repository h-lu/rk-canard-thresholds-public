module
public import RKPilot.Finite.MotionJet

/-! Regraphing identities. The normal multiplier uses the slope at the landing and the Hessian uses the transported direction. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Domain := Plane × ℝ
abbrev Surface := Plane → ℝ
abbrev Rule := Domain → Plane

def base (x : ℝ) : Plane := (0,x)
def vertical : Plane := (0,1)
def horizontal : Plane := (1,0)
def up : Domain := (0,1)
def lift (Z : Surface) (x : ℝ) : Domain := (base x, Z (base x))
def side (Z : Surface) (x : ℝ) := lin Z (base x) vertical
def param (Z : Surface) (x : ℝ) := lin Z (base x) horizontal
def project (f : Rule) (Z : Surface) (a : Plane) := (a.1,(f (a,Z a)).1)
def along (Z : Surface) (x : ℝ) (u : Plane) : Domain := (u,lin Z (base x) u)
def land (f : Rule) (Z : Surface) (x : ℝ) (u : Plane) : Plane :=
  (u.1,(lin f (lift Z x) (along Z x u)).1)
def off (p : ℝ) (X : Plane) := X.2-p*X.1
def factor (f : Rule) (Z H : Surface) (x y : ℝ) :=
  off (side H y) (lin f (lift Z x) up)

variable {x y : ℝ} {f : Rule} {Z H : Surface}

theorem expand (Z : Surface) (x : ℝ) (u : Plane) :
    lin Z (base x) u = param Z x * u.1 + side Z x * u.2 := by
  have e : u.1 • horizontal + u.2 • vertical = u := by ext <;> simp [vertical,horizontal]
  unfold param side lin
  calc
    _ = fderiv ℝ Z (base x) (u.1 • horizontal + u.2 • vertical) := by rw [e]
    _ = _ := by simp [mul_comm]

theorem plane_fst (a : ℝ) (p : Plane) : (a • p).1 = a*p.1 := rfl
theorem plane_snd (a : ℝ) (p : Plane) : (a • p).2 = a*p.2 := rfl
theorem domain_snd (a : ℝ) (p : Domain) : (a • p).2 = a*p.2 := rfl

theorem land_expand (f : Rule) (Z : Surface) (x : ℝ) (u : Plane) :
    (land f Z x u).2 = (land f Z x horizontal).2*u.1+(land f Z x vertical).2*u.2 := by
  have e : u.1 • along Z x horizontal + u.2 • along Z x vertical = along Z x u := by
    apply Prod.ext
    · ext <;> simp [along,vertical,horizontal]
    simp only [along,Prod.snd_add,domain_snd,expand Z x u]
    unfold param side; ring
  change (fderiv ℝ f (lift Z x) (along Z x u)).1 = _
  rw [← e,map_add,map_smul,map_smul]
  simp [land,lin,mul_comm]

structure Graph (f : Rule) (Z H : Surface) (x y : ℝ) : Prop where
  initial : ContDiffAt ℝ 2 Z (base x)
  step : ContDiffAt ℝ 2 f (lift Z x)
  final : ContDiffAt ℝ 2 H (base y)
  dest : (f (lift Z x)).1 = y
  equation : ∀ᶠ a in 𝓝 (base x), H (project f Z a) = (f (a,Z a)).2

namespace Graph
variable (m : Graph f Z H x y)
include m

theorem projected (u : Plane) :
    Jet (fun t : ℝ => project f Z (base x+t • u)) (base y)
      (land f Z x u) (0,(quad f (lift Z x) (along Z x u) +
        lin f (lift Z x) (quad Z (base x) u • up)).1) ∧
    Jet (fun t : ℝ => (f (base x+t • u,Z (base x+t • u))).2)
      (f (lift Z x)).2 (lin f (lift Z x) (along Z x u)).2
      (quad f (lift Z x) (along Z x u) + lin f (lift Z x) (quad Z (base x) u • up)).2 := by
  have a := Jet.line (base x) u
  have b := a.pair (Jet.along m.initial u)
  rw [show ((0:Plane),quad Z (base x) u) = quad Z (base x) u • up by simp [up]] at b
  have c := b.push m.step
  have proj {j : ℝ → Plane} {p q r : Plane} (d : Jet j p q r) :
      Jet (fun t => (j t).1) p.1 q.1 r.1 ∧ Jet (fun t => (j t).2) p.2 q.2 r.2 := by
    have e := (Jet.of_smooth d.smooth.fst).pair (Jet.of_smooth d.smooth.snd)
    have eq := e.unique d
    exact ⟨by rw [← eq.1,← eq.2.1,← eq.2.2]; exact Jet.of_smooth d.smooth.fst,
      by rw [← eq.1,← eq.2.1,← eq.2.2]; exact Jet.of_smooth d.smooth.snd⟩
  refine ⟨?_,(proj c).2⟩
  have v := (proj a).1.pair (proj c).1
  rw [← m.dest]
  exact v

theorem transport (u : Plane) :
    lin H (base y) (land f Z x u) = (lin f (lift Z x) (along Z x u)).2 ∧
    quad H (base y) (land f Z x u) =
      factor f Z H x y * quad Z (base x) u + off (side H y) (quad f (lift Z x) (along Z x u)) := by
  obtain ⟨a,b⟩ := m.projected u
  have eq := m.equation
  have e : ∀ᶠ t : ℝ in 𝓝 0,
      H (project f Z (base x+t • u)) = (f (base x+t • u,Z (base x+t • u))).2 := by
    have k := Jet.line (base x) u
    have s := k.first.continuousAt.tendsto
    rw [k.value] at s
    exact s.eventually eq
  have d := (a.push m.final).unique (b.congr e)
  refine ⟨d.2.1,?_⟩
  have s := d.2.2
  rw [expand] at s
  unfold factor off lin at *
  simp only [map_smul,Prod.fst_add,Prod.snd_add,plane_fst,plane_snd] at *
  linarith only [s]

theorem slope :
    param H y = factor f Z H x y * param Z x +
      off (side H y) (lin f (lift Z x) (horizontal,0)) := by
  have a := (m.transport horizontal).1
  rw [expand] at a
  have e : along Z x horizontal = (horizontal,(0:ℝ)) + param Z x • up := by
    simp [along,param,up]
  unfold factor off
  simp only [land,e,lin,map_add,map_smul,Prod.fst_add,Prod.snd_add,plane_fst,plane_snd] at *
  change param H y*1+_ = _ at a
  linarith only [a]

end Graph

end Motion

end
end RKPilot.Physical.Finite
