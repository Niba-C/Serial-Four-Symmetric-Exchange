import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DenseO2Axes

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

def EqualCols (_H : DenseO2At A B g r s k l δ) (d : J) : Prop :=
  A r d=A k d∧A s d=A l d

structure CrossR (_H : DenseO2At A B g r s k l δ) (d : J) : Prop where
  Ar : A r d=A l d
  As : A s d=0
  Ak : A k d=0
  Br : B d r= -B d k
  Bs : B d s=0
  Bl : B d l=0

theorem N_left [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {d : J} (ht : (B*A) d d≠0) : H.Left d := by
  by_contra hL
  by_cases hR : H.Right d
  · obtain ⟨i,ha,hb⟩ := nonzero_trace_isActive A B ht
    exact mul_ne_zero ha hb (H.right_inactive hMin C hR i)
  · exact ht (H.neutral_trace_zero hMin C hL hR)

theorem N_missing_inactive [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {d : J} (ht : (B*A) d d≠0) : A k d*B d k=0 := by
  by_contra hn
  rcases H.activeK_axis hMin C hn with D|D
  · exact ht (H.axis_trace_zero D)
  · exact ht (H.swapRS.axis_trace_zero D)

theorem N_cross_of_zero_row_sum [CharP K 3] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (ht : (B*A) d d≠0) (hBk : B d k≠0)
    (hsum : B d r+B d k=0) : H.CrossR d := by
  have hL := H.N_left hMin C ht
  obtain ⟨hBl,hBsum,hEq,hZero⟩ := H.left_missingK hMin C hL hBk
  have hBr : B d r= -B d k := by linear_combination hsum
  have hBs : B d s=0 := by linear_combination hBsum-hsum
  have hAk := (mul_eq_zero.mp (H.N_missing_inactive hMin C ht)).resolve_right hBk
  have hAr : A r d≠0 := by
    intro hz
    apply ht
    rw [Matrix.mul_apply,H.sum,hAk,hBl,hBs,hz]
    simp
  rcases hEq with he|he
  · exact False.elim (hAr (he.2.symm.trans hAk))
  · have hAs := he.2.symm.trans hAk
    exact ⟨he.1.symm,hAs,hAk,hBr,hBs,hBl⟩

theorem N_classify [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {p q d : J} (P : H.AxisK p) (Q : H.swapRS.swapKL.AxisK q)
    (ht : (B*A) d d≠0) :
    H.EqualCols d∨H.CrossR d∨H.swapRS.swapKL.CrossR d := by
  have hL := H.N_left hMin C ht
  have hSum := H.left_sum_row_zero hMin hL
  have hK := H.axis_pair_condition hMin P d
  have hL' := H.swapRS.swapKL.axis_pair_condition hMin Q d
  by_cases hsum : B d r+B d k=0
  · have hsum' : B d s+B d l=0 := by linear_combination hSum-hsum
    by_cases hBk : B d k=0
    · by_cases hBl : B d l=0
      · have hBr : B d r=0 := by simpa [hBk] using hsum
        have hBs : B d s=0 := by simpa [hBl] using hsum'
        exact False.elim (ht (by rw [Matrix.mul_apply,H.sum,hBr,hBs,hBk,hBl]; simp))
      · exact Or.inr (Or.inr (H.swapRS.swapKL.N_cross_of_zero_row_sum hMin
          (H.swapRS.both_swapKL (H.both_swapRS C)) ht hBl hsum'))
    · exact Or.inr (Or.inl (H.N_cross_of_zero_row_sum hMin C ht hBk hsum))
  · have hsum' : B d s+B d l≠0 := by
      intro hz
      exact hsum (by linear_combination hSum-hz)
    exact Or.inl ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hK).resolve_right hsum)).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp hL').resolve_right hsum')).symm⟩

theorem cross_annihilates_equal {d e : J} (D : H.CrossR d) (E : H.EqualCols e) :
    (B*A) d e=0 := by
  rw [Matrix.mul_apply,H.sum,D.Br,D.Bs,D.Bl,E.1]
  ring

theorem cross_diff_trace {d : J} (D : H.CrossR d) :
    (B*A) d d=(A r d-A k d)*B d r+(A s d-A l d)*B d s := by
  rw [Matrix.mul_apply,H.sum,D.Ak,D.As,D.Bs,D.Bl]
  ring

theorem difference_sum [CharP K 3] (hMin : MinimumFailure A B) :
    (∑ d,(A r d-A k d)*B d r) = 1 ∧
    (∑ d,(A s d-A l d)*B d s) = 1 := by
  constructor
  · calc
      _ = (A*B) r r-(A*B) k r := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 1 := by rw [hMin.1,Matrix.one_apply_eq,Matrix.one_apply_ne (Ne.symm H.hrk),sub_zero]
  · calc
      _ = (A*B) s s-(A*B) l s := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 1 := by rw [hMin.1,Matrix.one_apply_eq,Matrix.one_apply_ne (Ne.symm H.hsl),sub_zero]

theorem axes_contradiction [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {p q : J} (P : H.AxisK p) (Q : H.swapRS.swapKL.AxisK q) : False := by
  classical
  have hClass := fun d ht => H.N_classify hMin C P Q (d:=d) ht
  have hs := H.difference_sum hMin
  by_cases hU : ∃ d,(B*A) d d≠0∧H.EqualCols d
  · obtain ⟨e,he,E⟩ := hU
    have hZero : ∀ d,(A r d-A k d)*B d r=0 := by
      intro d
      by_cases ht : (B*A) d d=0
      · exact (H.zero_trace_diff_zero hMin C P Q ht).1
      · rcases hClass d ht with D|D|D
        · simp [D.1]
        · have hde := H.cross_annihilates_equal D E
          exact False.elim (mul_ne_zero ht he (by
            have h := minimum_trace_pair_zero A B hMin d e ht he
            simpa [pairTerm,hde] using h))
        · have E' : H.swapRS.swapKL.EqualCols e := ⟨E.2,E.1⟩
          have hde := H.swapRS.swapKL.cross_annihilates_equal D E'
          exact False.elim (mul_ne_zero ht he (by
            have h := minimum_trace_pair_zero A B hMin d e ht he
            simpa [pairTerm,hde] using h))
    rw [Fintype.sum_eq_zero _ hZero] at hs
    exact zero_ne_one hs.1
  · have hPoint : ∀ d,(B*A) d d=(A r d-A k d)*B d r+(A s d-A l d)*B d s := by
      intro d
      by_cases ht : (B*A) d d=0
      · have hz := H.zero_trace_diff_zero hMin C P Q ht
        simp [ht,hz.1,hz.2]
      · rcases hClass d ht with D|D|D
        · exact False.elim (hU ⟨d,ht,D⟩)
        · exact H.cross_diff_trace D
        · simpa [add_comm] using H.swapRS.swapKL.cross_diff_trace D
    have htr := gram_trace A B hMin.1
    change (∑ d,(B*A) d d)=(4:K) at htr
    rw [Finset.sum_congr rfl (fun d _=>hPoint d),Finset.sum_add_distrib,hs.1,hs.2] at htr
    have htwo : (2 : K) = 0 := by linear_combination -htr
    exact CharThree.two_ne htwo

theorem both_cycles_impossible [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles) : False := by
  obtain ⟨p,hp⟩ := H.active_at hMin k
  obtain ⟨q,hq⟩ := H.active_at hMin l
  rcases H.activeK_axis hMin C hp with P|P
  · exact H.axes_contradiction hMin C P (H.opposite_axis hMin C P hq)
  · exact H.swapRS.axes_contradiction hMin (H.both_swapRS C) P
      (H.swapRS.opposite_axis hMin (H.both_swapRS C) P hq)

end DenseO2At
end
end SerialFour

#print axioms SerialFour.DenseO2At.N_classify
#print axioms SerialFour.DenseO2At.both_cycles_impossible
