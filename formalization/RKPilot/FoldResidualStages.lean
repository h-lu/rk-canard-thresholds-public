module
public import RKPilot.CoupledTransport

/-! Stage identities for the shifted fold residual. The horizontal stage rate is
expanded about its value on the unshifted graph at the source. -/
@[expose] public section
namespace RKPilot.SmallStep.FoldResidual
open A06
noncomputable section
variable {n : ℕ} {T : Table n}

def hermite (x : ℝ) := x^2-1/4

def shift (T : Table n) : ℝ := (Cubic.alpha T - Cubic.beta T)/2

def mean (T : Table n) : Vec n →L[ℝ] ℝ :=
  ∑ i, T.2.1 i • ContinuousLinearMap.proj i

theorem mean_apply (T : Table n) (v : Vec n) : mean T v = ∑ i, T.2.1 i*v i := by
  simp [mean]

/-- One quarter of the stage vector d in (3.25). -/
def mode (T : Table n) : Vec n :=
  (1/4 : ℝ) • (T.2.2*T.2.2) - (1/2 : ℝ) • row T.1 T.2.2 - shift T • (1 : Vec n)

def gamma (T : Table n) : ℝ := -4 * mean T (row T.1 (mode T))

private theorem row_one (o : orderTwo T) : row T.1 (1 : Vec n) = T.2.2 := by
  ext i
  simpa [row_apply] using o.1 i

private theorem mean_one (o : orderTwo T) : mean T (1 : Vec n) = 1 := by
  simpa [mean_apply] using o.2.1

private theorem mean_nodes (o : orderTwo T) : mean T T.2.2 = 1/2 := by simpa only [mean_apply] using o.2.2

private theorem shift_eq (T : Table n) :
    shift T = mean T (T.2.2*T.2.2)/4 - mean T (row T.1 T.2.2)/2 := by
  simp only [shift, Cubic.alpha, Cubic.beta, mean_apply, Pi.mul_apply, row_apply, sq]
  ring

theorem mean_mode (o : orderTwo T) : mean T (mode T) = 0 := by
  simp only [mode, map_sub, map_smul, smul_eq_mul, mean_one o, shift_eq]
  ring

private theorem inverse_row (T : Table n) (v : Vec n) (i : Fin n) :
    row (inverseTable T).1 v i = mean T v - row T.1 v i := by
  rw [row_apply, mean_apply, row_apply]
  simp only [inverseTable, sub_mul, Finset.sum_sub_distrib]

theorem inverse_coefficients (o : orderTwo T) :
    shift (inverseTable T) = shift T ∧ mode (inverseTable T) = mode T ∧
      gamma (inverseTable T) = -gamma T := by
  obtain ⟨_,ha,hb⟩ := Cubic.inverse_coordinates o
  have hq : shift (inverseTable T) = shift T := by rw [shift,ha,hb,← shift]
  have hc : (inverseTable T).2.2 = (1 : Vec n)-T.2.2 := rfl
  have hu : mode (inverseTable T) = mode T := by
    ext i
    simp only [mode,hq,hc,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.one_apply,smul_eq_mul,
      inverse_row,map_sub,mean_one o,mean_nodes o,row_one o]
    ring
  refine ⟨hq,hu,?_⟩
  have hrow : row (inverseTable T).1 (mode T) = -row T.1 (mode T) := by
    ext i
    rw [inverse_row,mean_mode o,zero_sub,Pi.neg_apply]
  simp only [gamma,hu,hrow,map_neg]
  rw [show mean (inverseTable T) = mean T from rfl]
  ring

private theorem mean_norm {B : ℝ} (hb : ∑ i, |T.2.1 i| ≤ B) (v : Vec n) : |mean T v| ≤ B*‖v‖ := by
  rw [mean_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |T.2.1 i| * ‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg v)

private theorem mean_bound (hb : ∑ i, |T.2.1 i| ≤ 1) (v : Vec n) : |mean T v| ≤ ‖v‖ := by
  simpa using mean_norm hb v

private theorem row_bound (hA : RowBound T.1 1) (v : Vec n) : ‖row T.1 v‖ ≤ ‖v‖ := by
  simpa using row_norm zero_le_one hA v

private theorem tableau_bounds {B : ℝ} (o : orderTwo T) (hB : 1 ≤ B)
    (hA : RowBound T.1 B) (hb : ∑ i, |T.2.1 i| ≤ B) :
    ‖T.2.2‖ ≤ B ∧ |shift T| ≤ B^3 ∧ ‖mode T‖ ≤ 2*B^3 := by
  have B0 := zero_le_one.trans hB
  have one : ‖(1 : Vec n)‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ => by simp
  have hc := (row_norm B0 hA 1).trans (mul_le_mul_of_nonneg_left one B0)
  rw [row_one o,mul_one] at hc
  have hcc : ‖T.2.2*T.2.2‖ ≤ B^2 := (norm_mul_le ..).trans
    (by simpa only [sq] using mul_le_mul hc hc (norm_nonneg _) B0)
  have hac : ‖row T.1 T.2.2‖ ≤ B^2 := (row_norm B0 hA _).trans (by rw [sq]; gcongr)
  have hq : |shift T| ≤ B^3 := by
    rw [shift_eq]
    apply (abs_sub ..).trans
    rw [abs_div,abs_div]
    norm_num
    nlinarith only [(mean_norm hb _).trans (mul_le_mul_of_nonneg_left hcc B0),
      (mean_norm hb _).trans (mul_le_mul_of_nonneg_left hac B0),show 0 ≤ B^3 by positivity]
  refine ⟨hc,hq,?_⟩
  unfold mode
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_sub_le ..) _).trans
  simp only [norm_smul,Real.norm_eq_abs]
  norm_num
  nlinarith only [hcc,hac,mul_le_mul hq one (norm_nonneg _) (show 0 ≤ B^3 by positivity),
    mul_le_mul_of_nonneg_right hB (sq_nonneg B),sq_nonneg B]

theorem coefficient_bounds (o : orderTwo T) (hA : RowBound T.1 1) (hb : ∑ i, |T.2.1 i| ≤ 1) :
    ‖T.2.2‖ ≤ 1 ∧ |shift T| ≤ 1 ∧ ‖mode T‖ ≤ 2 ∧ |gamma T| ≤ 8 := by
  obtain ⟨hc,hq,hu⟩ := tableau_bounds o le_rfl hA hb
  norm_num at hq hu
  refine ⟨hc,hq,hu,?_⟩
  rw [gamma,abs_mul]
  norm_num
  linarith [(mean_bound hb _).trans ((row_bound hA _).trans hu)]

/-- E collects the terms remaining after the two leading stage vectors in the
fast rate equation. Products of vectors are componentwise. -/
private def higher (T : Table n) (a v : ℝ) (D : Vec n) : Vec n :=
  let A := row T.1
  let c := T.2.2
  (a^2-1/4) • (c*c) + v • A c + (2*a) • (c*A D) + A D*A D - A (A D)

/-- This identity holds for the selected, generally implicit stage vector, including
the quadratic displacement of the input. Here a=1/2-v and m=2x+k. -/
private theorem stage_equation (o : orderTwo T) {k l t x v : ℝ}
    (fixed : update T.1 k l (t,x,v+shift T*t^2)
      (selected T.1 k l (t,x,v+shift T*t^2)) = selected T.1 k l (t,x,v+shift T*t^2)) :
    let a := 1/2-v
    let m := 2*x+k
    let d := l-m*v
    let S := selected T.1 k l (t,x,v+shift T*t^2)
    let D : Vec n := fun i => v-excess (v+shift T*t^2) S i
    S.1 = t • (a • T.2.2 + row T.1 D) ∧
    D = (t*d) • T.2.2 + t^2 • mode T + (t*m) • row T.1 D + t^2 • higher T a v D := by
  intro a m d S D
  let A := row T.1
  have fast : (fun i => 1/2-excess (v+shift T*t^2) S i) = a • (1 : Vec n)+D := by
    ext i
    change 1/2-_ = a*1+(v-_)
    dsimp [a]
    ring
  have ex : excess (v+shift T*t^2) S = v • (1 : Vec n)-D := by
    ext i
    change _ = v*1-(v-_)
    ring
  have slow : (fun i => S.1 i-l) = S.1-l • (1 : Vec n) := by ext i; simp
  have fx := congrArg Prod.fst fixed
  have fy := congrArg Prod.snd fixed
  change t • A (fun i => 1/2-excess (v+shift T*t^2) S i) = S.1 at fx
  change t • A (fun i => S.1 i-l) + (t*m) • A (excess (v+shift T*t^2) S) = S.2 at fy
  have h1 : A (1 : Vec n) = T.2.2 := row_one o
  rw [fast,map_add,map_smul,h1] at fx
  rw [slow,ex,map_sub,map_sub,map_smul,map_smul,h1,← fx,map_smul,map_add,map_smul] at fy
  refine ⟨fx.symm,?_⟩
  ext i
  change v-(v+shift T*t^2-(S.1 i)^2+S.2 i) = _
  rw [← fx,← fy]
  simp only [mode,higher,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,Pi.one_apply,smul_eq_mul]
  dsimp only [A,a,m,d]
  ring

private theorem higher_bound (hA : RowBound T.1 1) {v a : ℝ} (ha : a = 1/2-v)
    (ha' : |a| ≤ 1) (hc : ‖T.2.2‖ ≤ 1) {D : Vec n} (hD : ‖D‖ ≤ 3) :
    ‖higher T a v D‖ ≤ 3*|v|+6*‖D‖ := by
  let A := row T.1
  have hr (f : Vec n) : ‖A f‖ ≤ ‖f‖ := row_bound hA f
  have square : |a^2-1/4| ≤ |v| *2 := by
    rw [show a^2-1/4 = -v*(a+1/2) by rw [ha]; ring, abs_mul, abs_neg]
    gcongr
    apply (abs_add_le ..).trans
    norm_num
    linarith
  have product (f : Vec n) : ‖T.2.2*f‖ ≤ ‖f‖ := (norm_mul_le ..).trans
    (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg f))
  have p₁ : ‖(a^2-1/4) • (T.2.2*T.2.2)‖ ≤ |v| *2 := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul square ((product _).trans hc) (norm_nonneg _) (by positivity)
  have p₂ : ‖v • A T.2.2‖ ≤ |v| := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left ((hr _).trans hc) (abs_nonneg v)
  have p₃ : ‖(2*a) • (T.2.2*A D)‖ ≤ 2*‖D‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    norm_num
    exact mul_le_mul (by linarith only [ha']) ((product _).trans (hr D)) (norm_nonneg _) (by norm_num)
  have p₄ : ‖A D*A D‖ ≤ 3*‖D‖ := (norm_mul_le ..).trans
    (mul_le_mul ((hr D).trans hD) (hr D) (norm_nonneg _) (by norm_num))
  change ‖_+_+_+_-A (A D)‖ ≤ _
  calc
    _ ≤ (((‖_‖+‖_‖)+‖_‖)+‖_‖)+‖A (A D)‖ := by
      exact (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl |>.trans
        (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl |>.trans
          (add_le_add (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl) le_rfl)))
    _ ≤ _ := by linarith only [p₁,p₂,p₃,p₄,(hr (A D)).trans (hr D)]

/-- Error in the first two nonconstant stage coefficients, before applying the
output weights. The estimates use the actual stage rates at the shifted input. -/
private theorem stage_bounds {t m d v η R : ℝ} {D : Vec n} (hA : RowBound T.1 1)
    (hc : ‖T.2.2‖ ≤ 1) (hu : ‖mode T‖ ≤ 2) (hD : ‖D‖ ≤ 3) (hv : |v| ≤ 1/4)
    (hvη : |v| ≤ η) (hd : |d| ≤ R*η) (hR : 1+|m| ≤ R) (small : |t| *R ≤ 1/32)
    (eq : D = (t*d) • T.2.2 + t^2 • mode T + (t*m) • row T.1 D +
      t^2 • higher T (1/2-v) v D) :
    let E := η+t^2
    ‖D-t^2 • mode T‖ ≤ 46*|t| *R*E ∧
    ‖D-(t*d) • T.2.2-t^2 • mode T-(t^3*m) • row T.1 (mode T)‖ ≤ 85*t^2*R^2*E := by
  intro E
  let A := row T.1
  let B := higher T (1/2-v) v D
  have r1 : 1 ≤ R := by linarith [abs_nonneg m]
  have mr : |m| ≤ R := by linarith
  have r0 := zero_le_one.trans r1
  have htR : |t| ≤ |t| *R := by simpa using mul_le_mul_of_nonneg_left r1 (abs_nonneg t)
  have ht : |t| ≤ 1 := by linarith
  have ts : t^2 ≤ |t| := by nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg t), sq_abs t]
  have tm : |t*m| ≤ |t| *R := by rw [abs_mul]; gcongr
  have he : η ≤ E := by dsimp [E]; linarith [sq_nonneg t]
  have e0 := (abs_nonneg v).trans (hvη.trans he)
  have hv' : |1/2-v| ≤ 1 := (abs_sub ..).trans (by norm_num; linarith)
  have hB : ‖B‖ ≤ 3*|v|+6*‖D‖ := higher_bound hA rfl hv' hc hD
  have scalar (b : ℝ) (f : Vec n) : ‖b • f‖ = |b| *‖f‖ := norm_smul b f
  have p₁ : ‖(t*d) • T.2.2‖ ≤ |t| *R*η := by
    rw [scalar,abs_mul,mul_assoc |t| R]
    calc
      _ ≤ (|t| *|d|)*1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have p₂ : ‖t^2 • mode T‖ ≤ t^2*2 := by rw [scalar,abs_of_nonneg (sq_nonneg t)]; gcongr
  have p₃ : ‖(t*m) • A D‖ ≤ |t| *R*‖D‖ := by rw [scalar]; exact mul_le_mul tm (row_bound hA D) (norm_nonneg _) (by positivity)
  have p₄ : ‖t^2 • B‖ = t^2*‖B‖ := by rw [scalar,abs_of_nonneg (sq_nonneg t)]
  have eq' : D = (t*d) • T.2.2 + t^2 • mode T + (t*m) • A D + t^2 • B := eq
  have total : ‖D‖ ≤ |t| *R*η + t^2*2 + |t| *R*‖D‖ + t^2*‖B‖ := calc
    _ = ‖(t*d) • T.2.2+t^2 • mode T+(t*m) • A D+t^2 • B‖ := congrArg norm eq'
    _ ≤ _ := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add p₁ p₂)) p₃)) p₄.le)
  have first : ‖D‖ ≤ 6*E := by
    have damp : |t| *R+6*t^2 ≤ 1/2 := by linarith only [small,ts,htR]
    have forcing : |t| *R*η ≤ η := by
      simpa using mul_le_mul_of_nonneg_right (small.trans (by norm_num : (1:ℝ)/32 ≤ 1)) ((abs_nonneg v).trans hvη)
    dsimp [E]
    nlinarith only [total,forcing,mul_le_mul_of_nonneg_left hB (sq_nonneg t),
      mul_le_mul_of_nonneg_right damp (norm_nonneg D),mul_le_mul_of_nonneg_left hv (sq_nonneg t),
      (abs_nonneg v).trans hvη,sq_nonneg t]
  have higherE : ‖B‖ ≤ 39*E := by linarith only [hB,hvη,he,first]
  have apart : ‖D-t^2 • mode T‖ ≤ 46*|t| *R*E := by
    have id : D-t^2 • mode T = (t*d) • T.2.2 + (t*m) • A D + t^2 • B := by
      conv_lhs => lhs; rw [eq']
      abel
    rw [id]
    have p₅ : t^2*‖B‖ ≤ |t| *R*(39*E) :=
      mul_le_mul (ts.trans htR) higherE (norm_nonneg _) (by positivity)
    have p₆ := mul_le_mul_of_nonneg_left first (show 0 ≤ |t| *R by positivity)
    have p₇ := mul_le_mul_of_nonneg_left he (show 0 ≤ |t| *R by positivity)
    have bound := (norm_add_le _ _).trans (add_le_add ((norm_add_le ..).trans (add_le_add p₁ p₃)) p₄.le)
    linarith only [bound,p₅,p₆,p₇]
  refine ⟨apart,?_⟩
  have id : D-(t*d) • T.2.2-t^2 • mode T-(t^3*m) • A (mode T) =
      (t*m) • A (D-t^2 • mode T) + t^2 • B := by
    conv_lhs => lhs; lhs; lhs; rw [eq']
    rw [map_sub,map_smul,smul_sub,smul_smul,show t*m*t^2 = t^3*m by ring]
    abel
  rw [id]
  apply (norm_add_le ..).trans
  rw [scalar,p₄]
  have p₈ := mul_le_mul tm ((row_bound hA _).trans apart) (norm_nonneg _) (show 0 ≤ |t| *R by positivity)
  have rr : 1 ≤ R^2 := by nlinarith only [r1,sq_nonneg (R-1)]
  have p₉ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rr (show 0 ≤ 39*E by positivity)) (sq_nonneg t)
  nlinarith only [p₈,mul_le_mul_of_nonneg_left higherE (sq_nonneg t),p₉,
    show |t|^2*R^2*E=t^2*R^2*E by rw [sq_abs]]

private theorem output_equations (o : orderTwo T) {k l t x v : ℝ} :
    let W := v+shift T*t^2
    let a := 1/2-v
    let S := selected T.1 k l (t,x,W)
    let D : Vec n := fun i => v-excess W S i
    let A := row T.1
    let y := mean T D
    let p := mean T (A D)
    let O := out T k l (t,x,W)
    S.1 = t • (a • T.2.2 + A D) →
    O.1 = x+t*(a+y) ∧ O.2 = A05.graph k W x+t*(x+k/2-l)+t^2*(a/2+p) := by
  intro W a S D A y p O first
  constructor
  · have fast : (fun i => 1/2-excess W S i) = a • (1 : Vec n)+D := by
      ext i
      change 1/2-_ = a*1+(v-_)
      dsimp [a]; ring
    rw [show O.1 = x+t*mean T (fun i => 1/2-excess W S i) by
      rw [mean_apply]; exact output_abscissa T k l t (x,W),fast,map_add,map_smul,mean_one o]
    simp [y]
  · have fieldY : (fun i => (A05.field k l (stages T.1 k l (t,x,W) i)).2) =
        (x+k/2-l) • (1 : Vec n) + S.1 := by
      ext i
      simp only [stages,affine_field,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
      dsimp only [S]; ring
    have snd : O.2 = A05.graph k W x +
        t * mean T (fun i => (A05.field k l (stages T.1 k l (t,x,W) i)).2) := by
      simp [O,W,out,stepOutput,Prod.snd_sum,base,mean_apply]
    rw [snd,fieldY,map_add,map_smul,mean_one o,first,map_smul,map_add,map_smul,mean_nodes o]
    simp only [smul_eq_mul]
    dsimp only [p,W,A,a,D,S]
    ring
/-- Uniform signed-step estimate of the two *output* rates. The input is the
physical graph height B_k(x)+v+q t². The third-order cancellation uses bᵀd=0. -/
theorem output_rates (o : orderTwo T) (hA : RowBound T.1 1) (hb : ∑ i, |T.2.1 i| ≤ 1)
    {k l t x v η R : ℝ} (hl : |l| ≤ 1) (hv : |v| ≤ 1/4)
    (hW : |v+shift T*t^2| < 1/4) (hη : |v|+|l| ≤ η)
    (hR : 1+|2*x+k| ≤ R) (small : |t| *R ≤ 1/32) :
    let a := 1/2-v
    let m := 2*x+k
    let d := l-m*v
    let E := η+t^2
    let U := mean T (row T.1 (mode T))
    let O := out T k l (t,x,v+shift T*t^2)
    ∃ y p : ℝ, O.1 = x+t*(a+y) ∧
      O.2 = A05.graph k (v+shift T*t^2) x + t*(x+k/2-l) + t^2*(a/2+p) ∧
      |y| ≤ 3 ∧ |y| ≤ 46*|t| *R*E ∧ |p-t^2*U| ≤ 46*|t| *R*E ∧
      |y-t*d/2-t^3*m*U| ≤ 85*t^2*R^2*E := by
  intro a m d E U O
  let W := v+shift T*t^2
  let S := selected T.1 k l (t,x,W)
  let D : Vec n := fun i => v-excess W S i
  let A := row T.1
  have dom : (t,x,W) ∈ domain 1 k := ⟨by
    change |t| *1*(1+|2*x+k|) < 1/16
    linarith only [mul_le_mul_of_nonneg_left hR (abs_nonneg t),small],hW⟩
  obtain ⟨inside,fixed,_⟩ := selected_spec zero_le_one hA hl dom
  have hs : ‖S‖ ≤ 1 := by linarith [dom.1]
  have hD : ‖D‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    change |v-excess W S i| ≤ 3
    apply (abs_sub ..).trans
    linarith [excess_bound hW.le hs i]
  obtain ⟨hc,_,hu,_⟩ := coefficient_bounds o hA hb
  obtain ⟨first,eq⟩ := stage_equation o fixed
  have hη' : |v| ≤ η := by linarith [abs_nonneg l]
  have hd : |d| ≤ R*η := by
    change |l-m*v| ≤ R*η
    apply (abs_sub ..).trans
    rw [abs_mul]
    have mr : |m| ≤ R := by dsimp [m]; linarith
    have r1 : 1 ≤ R := by linarith [abs_nonneg (2*x+k)]
    nlinarith only [mul_le_mul_of_nonneg_left hη (zero_le_one.trans r1),
      mul_le_mul_of_nonneg_right r1 (abs_nonneg l),mul_le_mul_of_nonneg_right mr (abs_nonneg v)]
  obtain ⟨apart,rem⟩ := stage_bounds hA hc hu hD hv hη' hd hR small eq
  let y := mean T D
  let p := mean T (A D)
  obtain ⟨horizontal,vertical⟩ := output_equations o first
  refine ⟨y,p,horizontal,vertical,(mean_bound hb D).trans hD,?_,?_,?_⟩
  · have b := (mean_bound hb _).trans apart
    simpa only [map_sub,map_smul,mean_mode o,smul_eq_mul,mul_zero,sub_zero] using b
  · have b := (mean_bound hb _).trans ((row_bound hA _).trans apart)
    simpa only [map_sub,map_smul,smul_eq_mul] using b
  · have b := (mean_bound hb _).trans rem
    simp only [map_sub,map_smul,mean_nodes o,mean_mode o,smul_eq_mul,mul_zero,sub_zero] at b
    simpa only [div_eq_mul_inv,one_mul] using b

/-- S3.2 on the canonical reference datum. Signed weights and fully implicit
rows are allowed under common absolute budgets. No step derivative estimate is
an input. The output abscissa in the graph subtraction is the RK output. -/
theorem canonical_residual {B t x R : ℝ} (o : orderTwo T) (hB : 1 ≤ B)
    (rows : RowBound T.1 B) (weights : ∑ i, |T.2.1 i| ≤ B)
    (radius : 1+|2*x| ≤ R) (small : |t| *B^2*R ≤ 1/32) :
    let W := shift T*t^2
    let O := out T 0 0 (t,x,W)
    |O.2-A05.graph 0 W O.1-t^4*gamma T*hermite x| ≤ 116*B^6*R^3*|t|^5 := by
  intro W O
  let m := 2*x
  let A := row T.1
  let S := selected T.1 0 0 (t,x,W)
  let D : Vec n := fun i => 0-excess W S i
  let E := higher T (1/2) 0 D
  let y := mean T D
  let p := mean T (A D)
  let U := mean T (A (mode T))
  have B0 := zero_le_one.trans hB
  have R1 : 1 ≤ R := by linarith [abs_nonneg (2*x)]
  have R0 := zero_le_one.trans R1
  have mR : |m| ≤ R := by dsimp [m]; linarith
  have B2 : B ≤ B^2 := by nlinarith only [mul_le_mul_of_nonneg_right hB B0]
  have time : |t| *B^2 ≤ 1/32 := by
    have h := mul_le_mul_of_nonneg_left R1 (show 0 ≤ |t| *B^2 by positivity)
    linarith only [small,h]
  have rowtime : |t| *B ≤ 1/32 := (mul_le_mul_of_nonneg_left B2 (abs_nonneg _)).trans time
  have sqtime : (|t| *B^2)^2 ≤ (1/32:ℝ)^2 := pow_le_pow_left₀ (by positivity) time 2
  have sqrow : (|t| *B)^2 ≤ (1/32:ℝ)^2 := pow_le_pow_left₀ (by positivity) rowtime 2
  rw [mul_pow,sq_abs] at sqtime sqrow
  obtain ⟨hc,hq,hu⟩ := tableau_bounds o hB rows weights
  have dom : (t,x,W) ∈ domain B 0 := by
    constructor
    · change |t| *B*(1+|2*x+0|) < 1/16
      rw [add_zero]
      have br := mul_le_mul (mul_le_mul_of_nonneg_left B2 (abs_nonneg t)) radius
        (by positivity) (by positivity)
      linarith only [br,small]
    · change |shift T*t^2| < 1/4
      rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
      nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg t),sqtime,
        mul_le_mul_of_nonneg_right hB (show 0 ≤ B^3*t^2 by positivity)]
  obtain ⟨inside,fixed,_⟩ := selected_spec B0 rows (l := 0) (by norm_num) dom
  have hs : ‖S‖ ≤ 1 := by linarith [dom.1]
  have rough : ‖D‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    change |0-excess W S i| ≤ 3
    rw [zero_sub,abs_neg]
    exact (excess_bound dom.2.le hs i).trans (by norm_num)
  have fx : update T.1 0 0 (t,x,0+shift T*t^2) (selected T.1 0 0 (t,x,0+shift T*t^2)) =
      selected T.1 0 0 (t,x,0+shift T*t^2) := by simpa only [zero_add] using fixed
  obtain ⟨first,eq⟩ := stage_equation (v := 0) o fx
  obtain ⟨Xout,Yout⟩ := output_equations o first
  simp only [sub_zero,zero_add,add_zero,mul_zero,sub_self,zero_smul] at eq Xout Yout
  change D = t^2 • mode T+(t*m) • A D+t^2 • E at eq
  change O.1=x+t*(1/2+y) at Xout
  change O.2=A05.graph 0 W x+t*(x+0/2)+t^2*((1/2)/2+p) at Yout
  have rowN (v : Vec n) : ‖A v‖ ≤ B*‖v‖ := row_norm B0 rows v
  have eBound : ‖E‖ ≤ 5*B^2*‖D‖ := by
    have e : E = T.2.2*(A D)+A D*A D-A (A D) := by norm_num [E,higher,A]
    rw [e]
    have lin := (norm_mul_le T.2.2 (A D)).trans (mul_le_mul hc (rowN D) (norm_nonneg _) B0)
    have quad := (norm_mul_le (A D) (A D)).trans
      (mul_le_mul ((rowN D).trans (mul_le_mul_of_nonneg_left rough B0)) (rowN D) (norm_nonneg _) (by positivity))
    have nested := (rowN (A D)).trans (mul_le_mul_of_nonneg_left (rowN D) B0)
    nlinarith only [lin,quad,nested,norm_add_le (T.2.2*(A D)) (A D*A D),
      norm_sub_le (T.2.2*(A D)+A D*A D) (A (A D))]
  have qN (v : Vec n) : ‖t^2 • v‖ = t^2*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
  have tmN (v : Vec n) : ‖(t*m) • A v‖ ≤ (|t| *|m| *B)*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,mul_assoc (|t| *|m|) B]
    exact mul_le_mul_of_nonneg_left (rowN v) (by positivity)
  let damping := |t| *|m| *B+5*t^2*B^2
  have damp : damping ≤ 1/2 := by
    have br := mul_le_mul (mul_le_mul_of_nonneg_left B2 (abs_nonneg t)) mR (abs_nonneg _) (by positivity)
    dsimp [damping]
    nlinarith only [br,small,sqrow]
  have errN : ‖(t*m) • A D‖+‖t^2 • E‖ ≤ damping*‖D‖ := by
    rw [qN]
    dsimp [damping]
    nlinarith only [tmN D,mul_le_mul_of_nonneg_left eBound (sq_nonneg t)]
  have firstN : ‖D‖ ≤ 4*B^3*t^2 := by
    have bound : ‖D‖ ≤ ‖t^2 • mode T‖+‖(t*m) • A D‖+‖t^2 • E‖ := calc
      _ = _ := congrArg norm eq
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    rw [qN] at bound
    nlinarith only [bound,errN,mul_le_mul_of_nonneg_left hu (sq_nonneg t),
      mul_le_mul_of_nonneg_right damp (norm_nonneg D)]
  have apart : ‖D-t^2 • mode T‖ ≤ 24*B^4*|t|^3*R := by
    have id : D-t^2 • mode T=(t*m) • A D+t^2 • E := by
      conv_lhs => lhs; rw [eq]
      abel
    have c : damping ≤ 6*|t| *B*R := by
      have h : |t| *B ≤ R := rowtime.trans ((by norm_num : (1:ℝ)/32 ≤ 1).trans R1)
      dsimp [damping]
      nlinarith only [mul_le_mul_of_nonneg_left mR (show 0 ≤ |t| *B by positivity),
        mul_le_mul_of_nonneg_left h (show 0 ≤ |t| *B by positivity),
        show |t|^2*B^2=t^2*B^2 by rw [sq_abs]]
    rw [id]
    apply ((norm_add_le ..).trans errN).trans
    apply (mul_le_mul c firstN (norm_nonneg _) (by positivity)).trans_eq
    rw [← sq_abs t]; ring
  have third : ‖D-t^2 • mode T-(t^3*m) • A (mode T)‖ ≤ 44*B^5*|t|^4*R^2 := by
    have id : D-t^2 • mode T-(t^3*m) • A (mode T) = (t*m) • A (D-t^2 • mode T)+t^2 • E := by
      conv_lhs => lhs; lhs; rw [eq]
      rw [map_sub,map_smul,smul_sub,smul_smul,show t*m*t^2=t^3*m by ring]
      abel
    rw [id]
    apply (norm_add_le ..).trans
    rw [qN]
    have tR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mR (abs_nonneg t)) B0
    have p₃ := (tmN _).trans (mul_le_mul tR apart (norm_nonneg _) (by positivity))
    have p₄ := mul_le_mul_of_nonneg_left (eBound.trans (mul_le_mul_of_nonneg_left firstN (by positivity))) (sq_nonneg t)
    have r2 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
    have last := mul_le_mul_of_nonneg_right r2 (show 0 ≤ 20*B^5*|t|^4 by positivity)
    rw [← sq_abs t] at p₃ p₄ ⊢
    nlinarith only [p₃,p₄,last]
  have y0 : |y| ≤ 1 := by
    have h := (mean_norm weights D).trans (mul_le_mul_of_nonneg_left firstN B0)
    nlinarith only [h,sqtime]
  have y1 : |y| ≤ 24*B^5*|t|^3*R := by
    have h := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left apart B0)
    simp only [map_sub,map_smul,mean_mode o,smul_eq_mul,mul_zero,sub_zero] at h
    exact h.trans_eq (by ring)
  have p1 : |p-t^2*U| ≤ 24*B^6*|t|^3*R := by
    have h := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left
      ((rowN _).trans (mul_le_mul_of_nonneg_left apart B0)) B0)
    simp only [map_sub,map_smul,smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have y3 : |y-t^3*m*U| ≤ 44*B^6*|t|^4*R^2 := by
    have h := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left third B0)
    simp only [map_sub,map_smul,mean_mode o,smul_eq_mul,mul_zero,sub_zero] at h
    exact h.trans_eq (by ring)
  have alg : O.2-A05.graph 0 W O.1-t^4*gamma T*hermite x =
      -m*t*(y-t^3*m*U)+t^2*(p-t^2*U)-t^2*(1+y)*y := by
    rw [Xout,Yout,show gamma T=-4*U from rfl]
    dsimp [A05.graph,m,hermite]; ring
  rw [alg]
  apply (abs_sub ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  simp only [abs_mul,abs_neg,abs_pow]
  have y2 : |1+y| ≤ 2 := (abs_add_le ..).trans (by rw [abs_one]; linarith)
  have e₁ := mul_le_mul (mul_le_mul_of_nonneg_right mR (abs_nonneg t)) y3 (abs_nonneg _) (by positivity)
  have e₂ := mul_le_mul_of_nonneg_left p1 (sq_nonneg |t|)
  have e₃ := mul_le_mul (mul_le_mul_of_nonneg_left y2 (sq_nonneg |t|)) y1 (abs_nonneg _) (by positivity)
  have r3 : R ≤ R^3 := by nlinarith only [mul_le_mul_of_nonneg_right R1 (sq_nonneg R),
    mul_le_mul_of_nonneg_right R1 R0]
  have lift := mul_le_mul_of_nonneg_right r3 (show 0 ≤ B^6*|t|^5 by positivity)
  have liftB := mul_le_mul_of_nonneg_right hB (show 0 ≤ B^5*|t|^5*R by positivity)
  nlinarith only [e₁,e₂,e₃,lift,liftB]

/-- Dividing the canonical residual costs three powers of the signed step.
The zero-step value here is zero, as follows also by squeezing this estimate. -/
theorem canonical_quotient {B t x R : ℝ} (o : orderTwo T) (hB : 1 ≤ B)
    (rows : RowBound T.1 B) (weights : ∑ i, |T.2.1 i| ≤ B)
    (radius : 1+|2*x| ≤ R) (small : |t| *B^2*R ≤ 1/32) :
    let W := shift T*t^2
    let O := out T 0 0 (t,x,W)
    |(O.2-A05.graph 0 W O.1)/t^3-t*gamma T*hermite x| ≤ 116*B^6*R^3*t^2 := by
  intro W O
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have est := canonical_residual o hB rows weights radius small
  rw [show (O.2-A05.graph 0 W O.1)/t^3-t*gamma T*hermite x =
      (O.2-A05.graph 0 W O.1-t^4*gamma T*hermite x)/t^3 by field_simp,
    abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr ht) 3)]
  apply est.trans_eq
  rw [← sq_abs t]; ring

/-- The canonical signed quotient at fixed abscissa, with value zero at t=0. -/
def canonicalDivided (T : Table n) (x t : ℝ) : ℝ :=
  let W := shift T*t^2
  let O := out T 0 0 (t,x,W)
  (O.2-A05.graph 0 W O.1)/t^3

open Filter Asymptotics Topology in
theorem canonical_divided_derivative {B : ℝ} (o : orderTwo T) (hB : 1 ≤ B)
    (rows : RowBound T.1 B) (weights : ∑ i, |T.2.1 i| ≤ B) (x : ℝ) :
    HasDerivAt (canonicalDivided T x) (gamma T*hermite x) 0 := by
  let R := 1+|2*x|
  have zero : canonicalDivided T x 0 = 0 := by simp [canonicalDivided]
  have near : ∀ᶠ t : ℝ in 𝓝 0, |t| *B^2*R ≤ 1/32 := by
    have cont : Continuous (fun t : ℝ => |t| *B^2*R) := by fun_prop
    exact cont.continuousAt.tendsto.eventually_le_const (by norm_num)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (by decide : 1 < 2))
  apply IsBigO.of_bound (116*B^6*R^3)
  filter_upwards [near] with t ht
  simp only [zero_add,zero,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t),← mul_assoc]
  exact canonical_quotient o hB rows weights le_rfl ht

/-- A single step budget and fifth-order polynomial majorant for every forward
and complementary tableau in a compact manuscript family. -/
theorem family_canonical (F : Family) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (θ : F.Param)
    (T : Table (F.stages θ.1)), (T = F.atParam θ ∨ T = inverseTable (F.atParam θ)) →
    ∀ t x : ℝ, |t| *B^2*(1+|2*x|) ≤ 1/32 →
    let W := shift T*t^2
    let O := out T 0 0 (t,x,W)
    |O.2-A05.graph 0 W O.1-t^4*gamma T*hermite x| ≤ 116*B^6*(1+|2*x|)^3*|t|^5 := by
  obtain ⟨B,hB,all⟩ := family_bounds F
  refine ⟨B,hB,?_⟩
  intro θ T which t x small
  obtain ⟨rows,back,weights⟩ := all θ
  rcases which with rfl | rfl
  · exact canonical_residual (F.order θ.1 θ.2) hB rows weights le_rfl small
  · exact canonical_residual (Cubic.inverse_coordinates (F.order θ.1 θ.2)).1 hB back weights le_rfl small

end
end RKPilot.SmallStep.FoldResidual
