import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Second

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

def BothCycles (_H : DenseO2At A B g r s k l δ) : Prop :=
  (∃ h p, DenseCyclePattern A B h p r s k l ∨ DenseCyclePattern A B h p s r k l) ∧
  (∃ h p, DenseCyclePattern A B h p r s l k ∨ DenseCyclePattern A B h p s r l k)

theorem both_swapRS (C : H.BothCycles) : H.swapRS.BothCycles := by
  obtain ⟨⟨h,p,P⟩,⟨d,q,Q⟩⟩ := C
  exact ⟨⟨h,p,P.symm⟩,⟨d,q,Q.symm⟩⟩

theorem both_swapKL (C : H.BothCycles) : H.swapKL.BothCycles := ⟨C.2,C.1⟩

theorem both_of_pattern [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p : J} (P : DenseCyclePattern A B h p r s k l) : H.BothCycles := by
  have hgh : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr P.hA_diff)
  have hpg : (B*A) p g≠0 := by rw [H.incoming,P.pB_r_s,zero_add,P.pB_l,add_zero]; exact P.pB_k
  have hhp : (B*A) h p≠0 := by
    rw [Matrix.mul_apply,H.sum,P.pA_r,P.pA_s,P.pA_k]
    simpa using mul_ne_zero P.hB_l P.pA_l
  have hT : tripleTerm (B*A) g h p≠0 := by
    have hhg := (mul_eq_zero.mp (H.no_recip hMin h)).resolve_left hgh
    have hgp := (mul_eq_zero.mp (H.no_recip hMin p)).resolve_right hpg
    unfold tripleTerm
    simp [H.trace_zero,hhg,hgp,hgh,hhp,hpg]
  obtain ⟨q,hFull⟩ := tripleEndpoint_exists A B hMin.1 hT
  obtain ⟨qAr,qAs,qAk,qAl,qBk⟩ := H.extension_pure hMin P hFull
  have hqR : H.Right q := by
    simpa [Right,H.incoming,qBk] using (H.extension_iff P).mp hFull |>.2
  obtain ⟨d,hdL,hdBk⟩ := H.force_other_left hMin P hFull
  have hgd : (B*A) g d≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr hdL)
  have hdq : (B*A) d q≠0 := by
    rw [Matrix.mul_apply,H.sum,qAr,qAs,qAl]
    simpa using mul_ne_zero hdBk qAk
  refine ⟨⟨h,p,Or.inl P⟩,d,q,?_⟩
  rcases H.cycle_pattern hMin hgd hdq hqR with Q|Q|Q|Q
  · exact False.elim (qAk Q.pA_k)
  · exact Or.inl Q
  · exact False.elim (qAk Q.pA_k)
  · exact Or.inr Q

theorem both_has_leftL (C : H.BothCycles) :
    ∃ h,H.Left h∧B h k=0∧B h l≠0 := by
  obtain ⟨h,p,P|P⟩ := C.1
  · exact ⟨h,P.hA_diff,P.hB_k,P.hB_l⟩
  · exact ⟨h,Ne.symm P.hA_diff,P.hB_k,P.hB_l⟩

theorem both_has_leftK (C : H.BothCycles) :
    ∃ h,H.Left h∧B h k≠0∧B h l=0 := by
  obtain ⟨h,p,P|P⟩ := C.2
  · exact ⟨h,P.hA_diff,P.hB_l,P.hB_k⟩
  · exact ⟨h,Ne.symm P.hA_diff,P.hB_l,P.hB_k⟩

theorem both_has_pureL (C : H.BothCycles) : ∃ p,H.PureL p := by
  obtain ⟨h,p,P|P⟩ := C.1
  · exact ⟨p,P.pA_r,P.pA_s,P.pA_k,P.pA_l,P.pB_r_s,P.pB_k,P.pB_l⟩
  · exact ⟨p,P.pA_s,P.pA_r,P.pA_k,P.pA_l,by simpa [add_comm] using P.pB_r_s,P.pB_k,P.pB_l⟩

theorem both_has_pureK (C : H.BothCycles) : ∃ p,H.PureK p := by
  obtain ⟨h,p,P|P⟩ := C.2
  · exact ⟨p,P.pA_r,P.pA_s,P.pA_l,P.pA_k,P.pB_r_s,P.pB_l,P.pB_k⟩
  · exact ⟨p,P.pA_s,P.pA_r,P.pA_l,P.pA_k,by simpa [add_comm] using P.pB_r_s,P.pB_l,P.pB_k⟩

theorem right_pure [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdR : H.Right d) : H.PureK d∨H.PureL d := by
  have hAr := H.right_equal_active hMin hdR
  by_cases hAk : A k d=A s d
  · by_cases hAl : A l d=A s d
    · exfalso
      have hAs : A s d≠0 := by
        intro hz
        obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d
        rcases H.coincident_or_distinct i with he|he|he|he
        · exact hi (by rw [he,hAr,hz])
        · exact hi (he.symm ▸ hz)
        · exact hi (by rw [he,hAk,hz])
        · exact hi (by rw [he,hAl,hz])
      have ht : (B*A) d d≠0 := by
        have he : (B*A) d d=A s d*(B*A) d g := by rw [Matrix.mul_apply,H.sum,H.incoming,hAr,hAk,hAl]; ring
        rw [he]; exact mul_ne_zero hAs hdR
      obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d ht).1
      rcases H.coincident_or_distinct i with he|he|he|he
      · exact hAs (by simpa [he,hAr] using hi)
      · exact hAs (he ▸ hi)
      · exact hAs (by simpa [he,hAk] using hi)
      · exact hAs (by simpa [he,hAl] using hi)
    · obtain ⟨h,hL,hBk,hBl⟩ := H.both_has_leftL C
      have hgh : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr hL)
      have hhd : (B*A) h d≠0 := by
        rw [H.left_to_right hMin hL hdR,hBk,zero_mul,zero_add]
        exact mul_ne_zero hBl (sub_ne_zero.mpr hAl)
      exact H.cycle_predecessor hMin hgh hhd hdR
  · obtain ⟨h,hL,hBk,hBl⟩ := H.both_has_leftK C
    have hgh : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr hL)
    have hhd : (B*A) h d≠0 := by
      rw [H.left_to_right hMin hL hdR,hBl,zero_mul,add_zero]
      exact mul_ne_zero hBk (sub_ne_zero.mpr hAk)
    exact H.cycle_predecessor hMin hgh hhd hdR

theorem right_inactive [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdR : H.Right d) (i : Fin 4) : A i d*B d i=0 := by
  rcases H.right_pure hMin C hdR with hd|hd
  · rcases H.coincident_or_distinct i with h|h|h|h
    · simp [h,hd.1]
    · simp [h,hd.2.1]
    · simp [h,hd.2.2.2.2.2.1]
    · simp [h,hd.2.2.2.1]
  · rcases H.coincident_or_distinct i with h|h|h|h
    · simp [h,hd.1]
    · simp [h,hd.2.1]
    · simp [h,hd.2.2.1]
    · simp [h,hd.2.2.2.2.2.2]

theorem neutral_missingK [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d) :
    (A k d-A s d)*B d k=0 := by
  by_contra hn
  obtain ⟨hf,hBk⟩ := mul_ne_zero_iff.mp hn
  have hG : B d r+B d s+B d l≠0 := by
    intro hz
    have he : (B*A) d g=B d k := by rw [H.incoming]; linear_combination hz
    exact hdR (by unfold Right; rw [he]; exact hBk)
  obtain ⟨h,p,P|P⟩ := C.1
  · exact hBk (H.extension_row_k_zero hMin P ((H.extension_iff P).mpr
      ⟨sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hf)),hG⟩))
  · have he : A r d=A s d := not_not.mp hdL
    exact hBk (H.swapRS.extension_row_k_zero hMin P ((H.swapRS.extension_iff P).mpr
      ⟨by rw [he]; exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hf)),
        by rw [add_comm (B d s) (B d r)]; exact hG⟩))

theorem neutral_missingL [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d) :
    (A l d-A s d)*B d l=0 :=
  H.swapKL.neutral_missingK hMin (H.both_swapKL C) hdL hdR

theorem neutral_trace_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d) :
    (B*A) d d=0 := by
  have hAr : A r d=A s d := not_not.mp hdL
  have hg : (B*A) d g=0 := not_not.mp hdR
  rw [H.incoming] at hg
  have hk := H.neutral_missingK hMin C hdL hdR
  have hl := H.neutral_missingL hMin C hdL hdR
  rw [Matrix.mul_apply,H.sum,hAr]
  linear_combination A s d*hg+hk+hl

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2At.both_of_pattern
#print axioms SafeSerialFour.DenseO2At.right_pure
#print axioms SafeSerialFour.DenseO2At.neutral_trace_zero
