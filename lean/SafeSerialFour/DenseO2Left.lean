import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Both

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

theorem cycle_column_has_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p q : J} (P : DenseCyclePattern A B h p r s k l) (Q : H.PureK q) :
    A r h=0∨A s h=0 := by
  by_contra hn
  push_neg at hn
  rcases Q with ⟨qAr,qAs,qAk,qAl,qBs,qBk,qBl⟩
  have hFull : PairedFull A B h p g q := by
    rw [pairedFull_iff_ordered A B H.hrs H.hrk H.hrl H.hsk H.hsl H.hkl]
    constructor
    · have he : (A.submatrix ![r,s,k,l] ![h,p,g,q]).det =
          A l p*A k q*(A r h-A s h) := by
        rw [det_four]
        simp [Matrix.submatrix_apply,H.col,P.pA_r,P.pA_s,P.pA_k,qAr,qAs,qAl]
        ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero P.pA_l qAk) (sub_ne_zero.mpr P.hA_diff)
    · have he : (B.submatrix ![h,p,g,q] ![r,s,k,l]).det =
          -δ*B p k*B q l*B h l := by
        have hps : B p s= -B p r := by linear_combination P.pB_r_s
        have hqs : B q s= -B q r := by linear_combination qBs
        have hhs : B h s= -B h r-B h l := by linear_combination P.hB_sum
        rw [det_four]
        simp [Matrix.submatrix_apply,H.row_r,H.row_s,H.row_k,H.row_l,P.hB_k,
          P.pB_l,qBk,hps,hqs,hhs]
        ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) P.pB_k) qBl) P.hB_l
  have hR : (framePair A B h p).Reach l k := by
    refine ⟨?_,Or.inl (Or.inl (mul_ne_zero (show A l h≠0 by rw [P.hA_l]; exact hn.1) P.hB_l))⟩
    change (A l h*A k p-A l p*A k h)*(B h l*B p k-B h k*B p l)≠0
    rw [P.pA_k,P.hB_k,P.hA_k,mul_zero,zero_mul,zero_sub,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero P.pA_l hn.2)) (mul_ne_zero P.hB_l P.pB_k)
  have ha : (A.submatrix ![l,k,r] ![h,p,g]).det≠0 := by
    have he : (A.submatrix ![l,k,r] ![h,p,g]).det =
        A l p*(A r h-A s h) := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,H.col,P.pA_r,P.pA_k,P.hA_k]
      ring
    rw [he]; exact mul_ne_zero P.pA_l (sub_ne_zero.mpr P.hA_diff)
  have hb : (B.submatrix ![h,p,g] ![l,k,r]).det≠0 := by
    have he : (B.submatrix ![h,p,g] ![l,k,r]).det=δ*B h l*B p k := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,H.row_r,H.row_k,H.row_l,P.hB_k,P.pB_l]
      ring
    rw [he]; exact mul_ne_zero (mul_ne_zero H.delta_ne P.hB_l) P.pB_k
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 (Ne.symm H.hkl) (Ne.symm H.hrl)
    (Ne.symm H.hsl) (Ne.symm H.hrk) (Ne.symm H.hsk) H.hrs hR ⟨ha,hb⟩ hFull)

/-- A left donor with a nonzero missing row entry has exactly two nonzero
column entries, one active-row position and one missing position. -/
theorem left_missingL [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {h : J} (hL : H.Left h) (hBl : B h l≠0) :
    B h k=0 ∧ B h r+B h s+B h l=0 ∧
      ((A k h=A s h∧A l h=A r h)∨(A k h=A r h∧A l h=A s h)) ∧
      ((A r h=0∧A s h≠0)∨(A s h=0∧A r h≠0)) := by
  obtain ⟨p,P⟩ := H.both_has_pureL C
  obtain ⟨q,Q⟩ := H.both_has_pureK C
  have hgh : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr hL)
  have hhp : (B*A) h p≠0 := by
    rw [Matrix.mul_apply,H.sum,P.1,P.2.1,P.2.2.1]
    simpa using mul_ne_zero hBl P.2.2.2.1
  have hpg : (B*A) p g≠0 := by
    rw [H.incoming,P.2.2.2.2.1,zero_add,P.2.2.2.2.2.2,add_zero]
    exact P.2.2.2.2.2.1
  rcases H.cycle_pattern hMin hgh hhp hpg with R|R|R|R
  · refine ⟨R.hB_k,R.hB_sum,Or.inl ⟨R.hA_k,R.hA_l⟩,?_⟩
    rcases H.cycle_column_has_zero hMin R Q with hz|hz
    · exact Or.inl ⟨hz,fun he=>hL (hz.trans he.symm)⟩
    · exact Or.inr ⟨hz,fun he=>hL (he.trans hz.symm)⟩
  · exact False.elim (P.2.2.2.1 R.pA_k)
  · refine ⟨R.hB_k,by simpa [add_comm (B h s) (B h r)] using R.hB_sum,
      Or.inr ⟨R.hA_k,R.hA_l⟩,?_⟩
    have Q' : H.swapRS.PureK q := ⟨Q.2.1,Q.1,Q.2.2.1,Q.2.2.2.1,
      by simpa [add_comm] using Q.2.2.2.2.1,Q.2.2.2.2.2.1,Q.2.2.2.2.2.2⟩
    rcases H.swapRS.cycle_column_has_zero hMin R Q' with hz|hz
    · exact Or.inr ⟨hz,fun he=>hL (he.trans hz.symm)⟩
    · exact Or.inl ⟨hz,fun he=>hL (hz.trans he.symm)⟩
  · exact False.elim (P.2.2.2.1 R.pA_k)

theorem left_missingK [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {h : J} (hL : H.Left h) (hBk : B h k≠0) :
    B h l=0 ∧ B h r+B h s+B h k=0 ∧
      ((A l h=A s h∧A k h=A r h)∨(A l h=A r h∧A k h=A s h)) ∧
      ((A r h=0∧A s h≠0)∨(A s h=0∧A r h≠0)) :=
  H.swapKL.left_missingL hMin (H.both_swapKL C) hL hBk

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2At.cycle_column_has_zero
#print axioms SafeSerialFour.DenseO2At.left_missingL
