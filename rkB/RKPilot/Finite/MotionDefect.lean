module
public import RKPilot.Finite.MotionMixed

/-! Exact error identities. A constant displacement suffices at first order. An affine displacement follows the true tangent at second order. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

variable {x y : ℝ} {Z S : Surface} {f : Rule}

def error (Z S : Surface) : Surface := fun a => Z a-S a
def residual (f : Rule) (S : Surface) (a : Domain) :=
  (f a).2 - S (a.1.1,(f a).1)
def shifted (S : Surface) (x : ℝ) (u : Plane) (d p : ℝ) (t : ℝ) : Domain :=
  (base x + t • u, S (base x+t • u)+(d+t*p))
def test (f : Rule) (S : Surface) (x : ℝ) (u : Plane) (d p : ℝ) :=
  residual f S ∘ shifted S x u d p

theorem jet_parts {j : ℝ → Plane} {a b c : Plane} (h : Jet j a b c) :
    Jet (fun t => (j t).1) a.1 b.1 c.1 ∧ Jet (fun t => (j t).2) a.2 b.2 c.2 :=
  ⟨h.linear (.fst ℝ ℝ ℝ),h.linear (.snd ℝ ℝ ℝ)⟩

theorem test_jet (w : ContDiffAt ℝ 2 S (base x)) (d p : ℝ) (u : Plane)
    (e : S (base x)+d = Z (base x))
    (h : ContDiffAt ℝ 2 (residual f S) (lift Z x)) :
    let v : Domain := (u,lin S (base x) u+p)
    Jet (test f S x u d p) (residual f S (lift Z x))
      (lin (residual f S) (lift Z x) v)
      (quad (residual f S) (lift Z x) v + quad S (base x) u * lin (residual f S) (lift Z x) up) := by
  have a := (Jet.line (base x) u).pair ((Jet.along w u).add (Jet.line d p))
  rw [add_zero,e] at a
  have j := a.push h
  rw [show ((0:Plane),quad S (base x) u) = quad S (base x) u • up by simp [up]] at j
  simp only [lin,map_smul,smul_eq_mul] at j
  exact j

theorem tst_error (z : ContDiffAt ℝ 2 Z (base x)) (s : ContDiffAt ℝ 2 S (base x)) (u : Plane) :
    lin (error Z S) (base x) u = lin Z (base x) u - lin S (base x) u ∧
    quad (error Z S) (base x) u = quad Z (base x) u - quad S (base x) u :=
  ((Jet.along (z.sub s) u).unique ((Jet.along z u).sub (Jet.along s u))).2

namespace Graph
variable (a : Graph f Z Z x y) (j : ContDiffAt ℝ 2 S (base y))
include a j

theorem residual_smooth : ContDiffAt ℝ 2 (residual f S) (lift Z x) := by
  have k := j
  rw [← a.dest] at k
  have l : ContDiffAt ℝ 2 (fun v : Domain => (v.1.1,(f v).1)) (lift Z x) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk a.step.fst
  exact a.step.snd.sub (k.comp (lift Z x) l)

theorem residual_column :
    lin (residual f S) (lift Z x) up = off (side S y) (lin f (lift Z x) up) := by
  have d := jet_parts (Jet.along a.step up)
  have p := (Jet.const (0:ℝ)).pair d.1
  rw [a.dest] at p
  have m := d.2.sub (p.push j)
  have g := Jet.along (a.residual_smooth j) up
  have e : (fun t : ℝ => residual f S (lift Z x+t • up)) =
      (fun t => (f (lift Z x+t • up)).2 - S (0,(f (lift Z x+t • up)).1)) := by
    funext t; simp [residual,lift,up,base]
  rw [e] at g
  have t := (g.unique m).2.1
  change _ = _ - lin S (base y) _ at t
  rw [t,expand]; simp [off]

theorem residual_jet (u : Plane) :
    let E := error Z S
    let L := land f Z x u
    let V := along Z x u
    let R := residual f S
    lin E (base y) L = lin R (lift Z x) V ∧
    quad E (base y) L + side E y * ((quad f (lift Z x) V).1 +
      quad Z (base x) u * (lin f (lift Z x) up).1) =
        quad R (lift Z x) V + quad Z (base x) u * lin R (lift Z x) up := by
  have p := ((a.projected u).1.push (a.final.sub j))
  have z := (Jet.line (base x) u).pair (Jet.along a.initial u)
  have b := z.push (a.residual_smooth j)
  have e : (fun t : ℝ => error Z S (project f Z (base x+t • u))) =ᶠ[𝓝 0]
      (fun t : ℝ => residual f S (base x+t • u,Z (base x+t • u))) := by
    have c := (Jet.line (base x) u).first.continuousAt.tendsto
    rw [zero_smul,add_zero] at c
    filter_upwards [c.eventually a.equation] with t ht
    unfold error; rw [ht]; rfl
  have q := (p.unique (b.congr e)).2
  refine ⟨q.1,?_⟩
  have u₁ := q.2
  change quad (error Z S) (base y) _ + lin (error Z S) (base y) _ = _ at u₁
  rw [expand,show ((0:Plane),quad Z (base x) u) = quad Z (base x) u • up by simp [up]] at u₁
  simp only [lin,map_smul,Prod.fst_add,plane_fst,smul_eq_mul,mul_zero,zero_add] at u₁
  exact u₁

end Graph

end Motion

end
end RKPilot.Physical.Finite
