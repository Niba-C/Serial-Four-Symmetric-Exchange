import SerialFour.RankThreePairShape

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}

namespace RankThreePair
variable {g : J} {i j k : Fin 3} (G : RankThreePair A B g i j k)
include G

theorem not_both_missing_zero
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B) :
    ¬(A k g=0∧B g k=0) := by
  rintro ⟨hAk,hBk⟩
  obtain ⟨d,hd⟩ := rankThree_active_at A B hAB k
  have hdA := (mul_ne_zero_iff.mp hd).1
  have hdB := (mul_ne_zero_iff.mp hd).2
  have hIndA : ¬∃c:K,∀t,A t d=c*A t g := by
    rintro ⟨c,hc⟩
    exact hdA (by rw [hc k,hAk,mul_zero])
  have hIndB : ¬∃c:K,∀t,B d t=c*B g t := by
    rintro ⟨c,hc⟩
    exact hdB (by rw [hc k,hBk,mul_zero])
  have hBil : IsBilateral (pivotA A i g) (pivotB B i g) d :=
    ⟨pivotA_nonzero_of_not_proportional A i g d G.ai hIndA,
      pivotB_nonzero_of_not_proportional B i g d G.bi hIndB⟩
  have hPure := tracefree_pivot_pure A B hAB hTrace hNo i g d G.ai G.bi hBil
  have hpA := pureA_other_zero A G.ik G.ij G.jk.symm hPure.1
    (by rw [hAk,zero_div,zero_mul,sub_zero]; exact hdA)
  have hpB := pureB_other_zero B G.ik G.ij G.jk.symm hPure.2
    (by rw [hBk,zero_div,mul_zero,sub_zero]; exact hdB)
  have ht := hTrace d
  rw [donorTrace,sum_three_distinct _ G.ij G.ik G.jk,sub_eq_zero.mp hpA,sub_eq_zero.mp hpB] at ht
  field_simp [G.ai,G.bi] at ht
  have hz : A i g*B g i*(A k d*B d k)=0 := by
    linear_combination ht-A i d*B d i*G.opp
  exact mul_ne_zero (mul_ne_zero G.ai G.bi) hd hz

theorem dense_either
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B) :
    (A k g=0∧B g k≠0)∨(B g k=0∧A k g≠0) := by
  have hn := G.not_both_missing_zero hAB hTrace hNo
  rcases mul_eq_zero.mp G.zero with hA|hB
  · exact Or.inl ⟨hA,fun hB=>hn ⟨hA,hB⟩⟩
  · exact Or.inr ⟨hB,fun hA=>hn ⟨hA,hB⟩⟩

theorem denseRow (hBk : B g k≠0) : ∀t : Fin 3,B g t≠0 := by
  intro t
  rcases three_exhaust G.ij G.ik G.jk t with he|he|he
  · exact he.symm ▸ G.bi
  · exact he.symm ▸ G.bj
  · exact he.symm ▸ hBk

/-- With a dense row and missing column coordinate k, every donor active
at k has row proportional to g's. -/
theorem active_missing_row_parallel
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0) (hNo : ¬HasSerialPivot3 A B)
    (hAk : A k g=0) (hBk : B g k≠0)
    {d : J} (hd : A k d*B d k≠0) :
    ∃c:K,∀t,B d t=c*B g t := by
  by_contra hIndB
  have hdA := (mul_ne_zero_iff.mp hd).1
  have hdB := (mul_ne_zero_iff.mp hd).2
  have hIndA : ¬∃c:K,∀t,A t d=c*A t g := by
    rintro ⟨c,hc⟩
    exact hdA (by rw [hc k,hAk,mul_zero])
  have hBili : IsBilateral (pivotA A i g) (pivotB B i g) d :=
    ⟨pivotA_nonzero_of_not_proportional A i g d G.ai hIndA,
      pivotB_nonzero_of_not_proportional B i g d G.bi hIndB⟩
  have hBilj : IsBilateral (pivotA A j g) (pivotB B j g) d :=
    ⟨pivotA_nonzero_of_not_proportional A j g d G.aj hIndA,
      pivotB_nonzero_of_not_proportional B j g d G.bj hIndB⟩
  have hPurei := tracefree_pivot_pure A B hAB hTrace hNo i g d G.ai G.bi hBili
  have hPurej := tracefree_pivot_pure A B hAB hTrace hNo j g d G.aj G.bj hBilj
  have hpA := sub_eq_zero.mp (pureA_other_zero A G.ik G.ij G.jk.symm hPurei.1
    (by rw [hAk,zero_div,zero_mul,sub_zero]; exact hdA))
  have hAi : A i d≠0 := by
    intro hz
    have hzj : A j d=0 := by rw [hpA,hz,mul_zero]
    have ht := hTrace d
    rw [donorTrace,sum_three_distinct _ G.ij G.ik G.jk,hz,hzj,zero_mul,zero_mul,
      zero_add,zero_add] at ht
    exact hd ht
  have hAj : A j d≠0 := by rw [hpA]; exact mul_ne_zero (div_ne_zero G.aj G.ai) hAi
  have hZero : B d i=0∨B d j=0 := by
    obtain ⟨p,q,D⟩ := tracefree_active_pair A B hAB hTrace hNo k d hdA hdB
    rcases three_exhaust G.ij G.ik G.jk q with he|he|he
    · exact Or.inl ((mul_eq_zero.mp (he ▸ D.zero)).resolve_left hAi)
    · exact Or.inr ((mul_eq_zero.mp (he ▸ D.zero)).resolve_left hAj)
    · exact False.elim (D.ik he.symm)
  rcases hZero with hBi|hBj
  · have hBj : B d j≠0 := by
      intro hz
      have ht := hTrace d
      rw [donorTrace,sum_three_distinct _ G.ij G.ik G.jk,hBi,hz,mul_zero,mul_zero,
        zero_add,zero_add] at ht
      exact hd ht
    have hz := pureB_other_zero B G.ij G.ik G.jk hPurei.2
      (by rw [hBi,zero_mul,sub_zero]; exact hBj)
    rw [hBi,zero_mul,sub_zero] at hz
    exact hdB hz
  · have hBi : B d i≠0 := by
      intro hz
      have ht := hTrace d
      rw [donorTrace,sum_three_distinct _ G.ij G.ik G.jk,hBj,hz,mul_zero,mul_zero,
        zero_add,zero_add] at ht
      exact hd ht
    have hz := pureB_other_zero B G.ij.symm G.jk G.ik hPurej.2
      (by rw [hBj,zero_mul,sub_zero]; exact hBi)
    rw [hBj,zero_mul,sub_zero] at hz
    exact hdB hz

end RankThreePair
end
end SerialFour
#print axioms SerialFour.RankThreePair.dense_either
#print axioms SerialFour.RankThreePair.active_missing_row_parallel
