import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DenseO2Neutral

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem N_two_active_A_two_zeros_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g : J} (ht : (B*A) g g≠0) {r s i j : Fin 4} (hrs : r≠s) (hij : i≠j)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0)
    (hi : A i g=0) (hj : A j g=0) : False := by
  obtain ⟨d,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht hrs hr hs
  obtain ⟨u,v,_,_,_,_,_,hu,_,hv,_,_,_,_,_,hall⟩ := hp.witness
  have he (k : Fin 4) (hk : A k g=0) : k=v := by
    rcases hall k with he|he|he|he
    · exact False.elim ((mul_ne_zero_iff.mp hr).1 (he ▸ hk))
    · exact False.elim ((mul_ne_zero_iff.mp hs).1 (he ▸ hk))
    · exact False.elim (hu (he ▸ hk))
    · exact he
  exact hij ((he i hi).trans (he j hj).symm)

theorem no_reach_of_two_zero_each [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g h : J} (hT : pairTerm (B*A) g h≠0)
    (hAa : ∃ i j : Fin 4,i≠j∧A i g=0∧A j g=0)
    (hBa : ∃ i j : Fin 4,i≠j∧B g i=0∧B g j=0)
    (hAn : ∃ i j : Fin 4,i≠j∧A i g≠0∧A j g≠0)
    (hBn : ∃ i j : Fin 4,i≠j∧B g i≠0∧B g j≠0) :
    ∀ i j, ¬(framePair A B g h).Reach i j := by
  intro i j hr
  obtain ⟨e,hShape⟩ := senior_reachable_shape_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
    hT ⟨i,j,hr⟩
  let C := (framePair A B g h).rowPerm e
  obtain ⟨u,v,huv,hu,hv⟩ := hAa
  have hA : ∃ u v : Fin 4,u≠v∧C.a u=0∧C.a v=0 :=
    ⟨e.symm u,e.symm v,e.symm.injective.ne huv,by simpa [C,framePair,PairData.rowPerm] using hu,
      by simpa [C,framePair,PairData.rowPerm] using hv⟩
  obtain ⟨u,v,huv,hu,hv⟩ := hBa
  have hB : ∃ u v : Fin 4,u≠v∧C.b u=0∧C.b v=0 :=
    ⟨e.symm u,e.symm v,e.symm.injective.ne huv,by simpa [C,framePair,PairData.rowPerm] using hu,
      by simpa [C,framePair,PairData.rowPerm] using hv⟩
  obtain ⟨u,v,huv,hu,hv⟩ := hAn
  have hA' : ∃ u v : Fin 4,u≠v∧C.a u≠0∧C.a v≠0 :=
    ⟨e.symm u,e.symm v,e.symm.injective.ne huv,by simpa [C,framePair,PairData.rowPerm] using hu,
      by simpa [C,framePair,PairData.rowPerm] using hv⟩
  obtain ⟨u,v,huv,hu,hv⟩ := hBn
  have hB' : ∃ u v : Fin 4,u≠v∧C.b u≠0∧C.b v≠0 :=
    ⟨e.symm u,e.symm v,e.symm.injective.ne huv,by simpa [C,framePair,PairData.rowPerm] using hu,
      by simpa [C,framePair,PairData.rowPerm] using hv⟩
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
    C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport at hShape
  rcases hShape with H|H|H|H
  · obtain ⟨u,v,huv,hu,hv⟩ := hA
    have he (j : Fin 4) (hj : C.a j=0) : j=1 := by
      fin_cases j
      · exact False.elim (H.1 hj)
      · rfl
      · exact False.elim (H.2.2.1 hj)
      · exact False.elim (H.2.2.2.1 hj)
    exact huv ((he u hu).trans (he v hv).symm)
  · obtain ⟨u,v,huv,hu,hv⟩ := hA'
    have he (j : Fin 4) (hj : C.a j≠0) : j=1 := by
      fin_cases j
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.1)
      · rfl
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.2.2.1)
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.2.2.2.1)
    exact huv ((he u hu).trans (he v hv).symm)
  · obtain ⟨u,v,huv,hu,hv⟩ := hB
    have he (j : Fin 4) (hj : C.b j=0) : j=1 := by
      fin_cases j
      · exact False.elim (H.1 hj)
      · rfl
      · exact False.elim (H.2.2.1 hj)
      · exact False.elim (H.2.2.2.1 hj)
    exact huv ((he u hu).trans (he v hv).symm)
  · obtain ⟨u,v,huv,hu,hv⟩ := hB'
    have he (j : Fin 4) (hj : C.b j≠0) : j=1 := by
      fin_cases j
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.1)
      · rfl
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.2.2.1)
      · exact False.elim (hj H.2.2.2.2.2.2.2.2.2.2.2.1)
    exact huv ((he u hu).trans (he v hv).symm)

namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

theorem activeK_noN_fixed [CharP K 3] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {h : J} (hr : A r h=A k h) (hs : A s h=0) (hk : A k h≠0) (hl : A l h=0)
    (hBk : B h k≠0) (hBl : B h l=0) (hSum : B h r+B h s+B h k=0) :
    (B*A) h h=0 := by
  by_contra ht
  have hBr : B h r=0 := by
    by_contra hn
    exact N_two_active_A_two_zeros_impossible A B hMin ht H.hrk H.hsl
      (mul_ne_zero (hr.symm ▸ hk) hn) (mul_ne_zero hk hBk) hs hl
  have hBs : B h s= -B h k := by linear_combination hSum-hBr
  have hBs' : B h s≠0 := by rw [hBs]; exact neg_ne_zero.mpr hBk
  obtain ⟨p,_,hT⟩ := minimum_nonzero_trace_partner_charThree A B hMin h ht
  have hNR := no_reach_of_two_zero_each A B hMin hT
    ⟨s,l,H.hsl,hs,hl⟩ ⟨r,l,H.hrl,hBr,hBl⟩
    ⟨r,k,H.hrk,hr.symm ▸ hk,hk⟩ ⟨s,k,H.hsk,hBs',hBk⟩
  have hT' : (framePair A B h p).gramDet≠0 := by rw [framePair_gram]; exact hT
  have hz := PairData.crossing_zero_of_active_of_noReach hNR hT' (k:=k)
    (Or.inl (mul_ne_zero hk hBk))
  change A k h*B p k=0∧A k p*B h k=0 at hz
  have pBk := (mul_eq_zero.mp hz.1).resolve_left hk
  have pAk := (mul_eq_zero.mp hz.2).resolve_right hBk
  have hpIn : ∀ i,A i p*B p i=0 := by
    intro i
    by_contra hi
    exact hT (minimum_trace_pair_zero A B hMin h p ht (by
      by_contra hzero
      have hpT := minimum_zero_trace_active_all_pair_zero A B hMin p hzero ⟨i,hi⟩ h
      apply hT
      unfold pairTerm at hpT ⊢
      linear_combination hpT))
  have hpTrace : (B*A) p p=0 := by
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro i
    rw [mul_comm]
    exact hpIn i
  have hhp : (B*A) h p = B h s*A s p := by
    rw [Matrix.mul_apply,H.sum,hBr,pAk,hBl]; ring
  have hph : (B*A) p h = B p r*A r h := by
    rw [Matrix.mul_apply,H.sum,hs,pBk,hl]; ring
  have hAs : A s p≠0 := by
    intro hz
    apply hT
    simp [pairTerm,hpTrace,hhp,hz]
  have hBr' : B p r≠0 := by
    intro hz
    apply hT
    simp [pairTerm,hpTrace,hph,hz]
  have pAr := (mul_eq_zero.mp (hpIn r)).resolve_right hBr'
  have pBs := (mul_eq_zero.mp (hpIn s)).resolve_left hAs
  by_cases hR : H.Right p
  · rcases H.right_pure hMin C hR with hp|hp
    · exact hAs hp.2.1
    · exact hAs hp.2.1
  have hL : H.Left p := by rw [Left,pAr]; exact Ne.symm hAs
  have hSum' := H.left_sum_row_zero hMin hL
  have pBl : B p l≠0 := by
    intro hz
    exact hBr' (by simpa [pBs,pBk,hz] using hSum')
  obtain ⟨_,_,hEq,hZ⟩ := H.left_missingL hMin C hL pBl
  rcases hEq with he|he
  · exact hAs (he.1.symm.trans pAk)
  · exact hAs (he.2.symm.trans ((mul_eq_zero.mp (hpIn l)).resolve_right pBl))

end DenseO2At
end
end SerialFour

#print axioms SerialFour.no_reach_of_two_zero_each
#print axioms SerialFour.DenseO2At.activeK_noN_fixed
