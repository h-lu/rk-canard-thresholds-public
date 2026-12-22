module
public import RKPilot.Finite.FocusPartial
public import RKPilot.Finite.ScanMark

/-! Signed rational enclosures of the main polynomial on the original parameter box. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open RKPilot.Enclosure LeanCert.Core
variable {q d t y k z : ℝ}

theorem rationals (s : Scan.Slice q d t y) :
    q ∈ box (3/4) (1+1/75000) ∧ d ∈ box (1/2) (3/2) ∧
    t ∈ box (3/4) (11/8) ∧ y ∈ box (1/2) (10201/10000) := by
  have i := s.gain_mem
  have j := s.chain_mem
  have l := s.moment_mem
  have h := s.arg
  norm_num [qRange,dRange,yRange,yMin,yMax,tRange,box,IntervalRat.mem_def] at i j l h ⊢
  exact ⟨i,j,l,h⟩

theorem core_rat (h : z ∈ Scan.core) : z ∈ box 1 (5/2) := by
  norm_num [Scan.core,box,IntervalRat.mem_def] at h ⊢
  exact h

set_option maxHeartbeats 700000

theorem core_error (s : Scan.Slice q d t y) (h : z ∈ Scan.core) :
    expansion q d t y z ∈ box (-3/1000) (3/1000) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b := core_rat h
  simp only [expansion,pow_succ,pow_zero]
  flow_bound

theorem core_slope (s : Scan.Slice q d t y) (h : z ∈ Scan.core) :
    dz q d t y z ∈ box (-55/10^5) (55/10^5) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b := core_rat h
  simp only [dz,tiny,sq]
  flow_bound

theorem flank_slope (s : Scan.Slice q d t y) (h : z ∈ Icc (1/4) 4) :
    dz q d t y z ∈ box (-1/100) (1/100) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b : z ∈ box (1/4) 4 := by norm_num [box,IntervalRat.mem_def] at h ⊢; exact h
  simp only [dz,tiny,sq]
  flow_bound

theorem marked_slope (a : t ∈ tRange) (j : d ∈ dRange) :
    dz Scan.qTop d t yMin 2 ∈ box (-49/10^6) (1/100) := by
  obtain ⟨i,_,_,l⟩ := rationals ⟨Scan.q_max,j,a,Scan.y_min⟩
  clear i l
  simp only [dz,tiny,sq,Scan.qTop,yMin]
  flow_bound

theorem curve_bound (s : Scan.Slice q d t y) (h : z ∈ Scan.core) :
    dzz t y z ∈ box (-1/100) (1/100) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b := core_rat h
  simp only [dzz,sq]
  flow_bound

theorem chain_bound (s : Scan.Slice q d t y) (h : z ∈ Scan.core) :
    dd t y z ∈ box (-48/10^6) (48/10^6) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b := core_rat h
  simp only [dd,dzd,tiny,sq]
  flow_bound

theorem gain_bound (s : Scan.Slice q d t y) (h : z ∈ Scan.core) :
    dq y z ∈ box 0 (1/100) ∧ dzq y ∈ box 0 (1/1000) ∧ dzd t y ∈ box (-1/10^10) (1/10^10) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have b := core_rat h
  refine ⟨?_,?_,?_⟩ <;> simp only [dq,dzq,dzd,tiny,sq] <;> flow_bound

end Focus

end Inner

end
end RKPilot.Physical.Finite
