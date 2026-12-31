import SerialFour.RankThreeDense
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}

namespace RankThreePair
variable {g : J} {i j k : Fin 3} (G : RankThreePair A B g i j k)
include G

/-- All active rows are parallel to a single dense row. Two different
missing coordinates suffice, since any active donor has exactly two actives. -/
theorem all_active_rows_parallel
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B)
    (hAk : A k g=0) (hBk : B g k≠0)
    {d : J} (hd : IsActive A B d) :
    ∃c:K,∀t,B d t=c*B g t := by
  obtain ⟨h,hh⟩ := rankThree_active_at A B hAB k
  obtain ⟨c,hc⟩ := G.active_missing_row_parallel hAB hTrace hNo hAk hBk hh
  have hcne : c≠0 := by
    intro hz
    exact (mul_ne_zero_iff.mp hh).2 (by rw [hc k,hz,zero_mul])
  have hDense : ∀t : Fin 3,B h t≠0 := by
    intro t
    rw [hc t]
    exact mul_ne_zero hcne (G.denseRow hBk t)
  obtain ⟨p,q,H⟩ := tracefree_active_pair A B hAB hTrace hNo k h
    (mul_ne_zero_iff.mp hh).1 (mul_ne_zero_iff.mp hh).2
  have hAq : A q h=0 := (mul_eq_zero.mp H.zero).resolve_right (hDense q)
  by_cases hdk : A k d*B d k≠0
  · exact G.active_missing_row_parallel hAB hTrace hNo hAk hBk hdk
  · by_cases hdq : A q d*B d q≠0
    · obtain ⟨e,he⟩ := H.active_missing_row_parallel hAB hTrace hNo hAq (hDense q) hdq
      refine ⟨e*c,fun t=>?_⟩
      rw [he t,hc t]
      ring
    · obtain ⟨r,hrA,hrB⟩ := hd
      obtain ⟨s,t,D⟩ := tracefree_active_pair A B hAB hTrace hNo r d hrA hrB
      have hrp : r=p := by
        rcases three_exhaust H.ij H.ik H.jk r with hz|hz|hz
        · exact False.elim (hdk (hz ▸ mul_ne_zero hrA hrB))
        · exact hz
        · exact False.elim (hdq (hz ▸ mul_ne_zero hrA hrB))
      have hsp : s=p := by
        rcases three_exhaust H.ij H.ik H.jk s with hz|hz|hz
        · exact False.elim (hdk (hz ▸ mul_ne_zero D.aj D.bj))
        · exact hz
        · exact False.elim (hdq (hz ▸ mul_ne_zero D.aj D.bj))
      exact False.elim (D.ij (hrp.trans hsp.symm))

/-- An initially inactive label cannot supply the i,j entry which would
cancel the common dense active row. This direct argument needs only that
one off-diagonal entry, not an exhaustive classification of inactive labels. -/
theorem inactive_offdiag_zero
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B)
    (hBk : B g k≠0) {d : J} (hd : ¬IsActive A B d) :
    A i d*B d j=0 := by
  by_contra hn
  have hAi := (mul_ne_zero_iff.mp hn).1
  have hBj := (mul_ne_zero_iff.mp hn).2
  have hBi : B d i=0 := by
    by_contra hz
    exact hd ⟨i,hAi,hz⟩
  have hAj : A j d=0 := by
    by_contra hz
    exact hd ⟨j,hz,hBj⟩
  have hIndA : ¬∃c:K,∀t,A t d=c*A t g := by
    rintro ⟨c,hc⟩
    have hc0 : c=0 := (mul_eq_zero.mp ((hc j).symm.trans hAj)).resolve_right G.aj
    exact hAi (by rw [hc i,hc0,zero_mul])
  have hIndB : ¬∃c:K,∀t,B d t=c*B g t := by
    rintro ⟨c,hc⟩
    have hc0 : c=0 := (mul_eq_zero.mp ((hc i).symm.trans hBi)).resolve_right G.bi
    exact hBj (by rw [hc j,hc0,zero_mul])
  have hPi := tracefree_pivot_pure A B hAB hTrace hNo i g d G.ai G.bi
    ⟨pivotA_nonzero_of_not_proportional A i g d G.ai hIndA,
      pivotB_nonzero_of_not_proportional B i g d G.bi hIndB⟩
  have hPj := tracefree_pivot_pure A B hAB hTrace hNo j g d G.aj G.bj
    ⟨pivotA_nonzero_of_not_proportional A j g d G.aj hIndA,
      pivotB_nonzero_of_not_proportional B j g d G.bj hIndB⟩
  have hBkD := pureB_other_zero B G.ij G.ik G.jk hPi.2
    (by rw [hBi,zero_mul,sub_zero]; exact hBj)
  rw [hBi,zero_mul,sub_zero] at hBkD
  have hNon : B d i-B d j*(B g i/B g j)≠0 := by
    rw [hBi,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hBj (div_ne_zero G.bi G.bj))
  have hz := pureB_other_zero B G.ij.symm G.jk G.ik hPj.2 hNon
  rw [hBkD,zero_sub] at hz
  exact neg_ne_zero.mpr (mul_ne_zero hBj (div_ne_zero hBk G.bj)) hz

/-- The common dense-row contribution contradicts the off-diagonal zero
and nonzero diagonal of the rectangular identity. -/
theorem dense_row_contradiction
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B)
    (hAk : A k g=0) (hBk : B g k≠0) : False := by
  classical
  have hPoint (d : J) :
      A i d*B d j*B g i=A i d*B d i*B g j := by
    by_cases hd : IsActive A B d
    · obtain ⟨c,hc⟩ := G.all_active_rows_parallel hAB hTrace hNo hAk hBk hd
      rw [hc i,hc j]
      ring
    · have hz : A i d*B d i=0 := by
        by_contra hn
        exact hd ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩
      rw [G.inactive_offdiag_zero hAB hTrace hNo hBk hd,hz,zero_mul,zero_mul]
  have he : (∑ d : J,A i d*B d j)*B g i=(∑ d : J,A i d*B d i)*B g j := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun d _=>hPoint d)
  change (A*B) i j*B g i=(A*B) i i*B g j at he
  rw [hAB,Matrix.one_apply_ne G.ij,Matrix.one_apply_eq,zero_mul,one_mul] at he
  exact G.bj he.symm

end RankThreePair
end
end SerialFour
#print axioms SerialFour.RankThreePair.dense_row_contradiction
