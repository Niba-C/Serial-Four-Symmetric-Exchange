import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Left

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

def NeutralK (_H : DenseO2At A B g r s k l δ) (d : J) : Prop :=
  A r d=A k d∧A s d=A k d∧A k d≠0∧A l d=0∧B d k≠0∧B d l=0∧
    B d r+B d s+B d k=0

theorem neutralK_shape [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d)
    (ha : A k d*B d k≠0) : H.NeutralK d := by
  obtain ⟨haK,hbK⟩ := mul_ne_zero_iff.mp ha
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp (H.neutral_missingK hMin C hdL hdR)).resolve_right hbK)
  have hr : A r d=A s d := not_not.mp hdL
  have hr' : A r d=A k d := hr.trans hs.symm
  have hs' := hs.symm
  have ht := H.neutral_trace_zero hMin C hdL hdR
  obtain ⟨q,Q⟩ := H.both_has_pureK C
  have hT := minimum_zero_trace_active_all_pair_zero A B hMin d ht ⟨k,ha⟩ q
  have hdq : (B*A) d q≠0 := by
    rw [Matrix.mul_apply,H.sum,Q.1,Q.2.1,Q.2.2.2.1]
    simpa using mul_ne_zero hbK Q.2.2.1
  have hqd : (B*A) q d=0 := by
    unfold pairTerm at hT
    rw [ht,zero_mul,zero_sub,neg_eq_zero] at hT
    exact (mul_eq_zero.mp hT).resolve_left hdq
  have hAl : A l d=0 := by
    have he : (B*A) q d=B q l*A l d := by
      rw [Matrix.mul_apply,H.sum,hr',hs',Q.2.2.2.2.2.1]
      linear_combination A k d*Q.2.2.2.2.1
    rw [he] at hqd
    exact (mul_eq_zero.mp hqd).resolve_left Q.2.2.2.2.2.2
  have hBl : B d l=0 := by
    have he := H.neutral_missingL hMin C hdL hdR
    rw [hAl,hs',zero_sub] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr haK)
  have hsum : (B*A) d g=0 := not_not.mp hdR
  rw [H.incoming,hBl,add_zero] at hsum
  exact ⟨hr',hs',haK,hAl,hbK,hBl,hsum⟩

theorem neutral_missing_both_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    {d e : J} (D : H.NeutralK d) (E : H.swapKL.NeutralK e) : False := by
  rcases D with ⟨dr,ds,dk,dl,dbk,dbl,dbs⟩
  rcases E with ⟨er,es,el,ek,ebl,ebk,ebs⟩
  have ht : (B*A) d d=0 := by rw [Matrix.mul_apply,H.sum,dr,ds,dl]; linear_combination A k d*dbs
  have hT := minimum_zero_trace_active_all_pair_zero A B hMin d ht ⟨k,mul_ne_zero dk dbk⟩ e
  have hde : (B*A) d e = -B d k*A l e := by
    rw [Matrix.mul_apply,H.sum,er,es,ek,dbl]
    linear_combination A l e*dbs
  have hed : (B*A) e d = -B e l*A k d := by
    rw [Matrix.mul_apply,H.sum,dr,ds,dl,ebk]
    linear_combination A k d*ebs
  unfold pairTerm at hT
  rw [ht,zero_mul,zero_sub,neg_eq_zero,hde,hed] at hT
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr dbk) el) (mul_ne_zero (neg_ne_zero.mpr ebl) dk) hT

/-- A neutral donor active at l and a left donor active at k with support
at r give an explicit serial flag. The zero-pair identity forces the
neutral donor's other row entry to be at s. -/
theorem neutralL_leftK_cross [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d h : J} (D : H.swapKL.NeutralK d)
    (hr : A r h=A k h) (hs : A s h=0) (hk : A k h≠0) (hl : A l h=0)
    (hBk : B h k≠0) (hBl : B h l=0)
    (hSum : B h r+B h s+B h k=0) : False := by
  rcases D with ⟨dr,ds,dl,dk,dbl,dbk,dbs⟩
  have ht : (B*A) d d=0 := by rw [Matrix.mul_apply,H.sum,dr,ds,dk]; linear_combination A l d*dbs
  have hT := minimum_zero_trace_active_all_pair_zero A B hMin d ht ⟨l,mul_ne_zero dl dbl⟩ h
  have hhd : (B*A) h d = -B h k*A l d := by
    rw [Matrix.mul_apply,H.sum,dr,ds,dk,hBl]; linear_combination A l d*hSum
  have hdh : (B*A) d h = B d r*A k h := by rw [Matrix.mul_apply,H.sum,hr,hs,hl,dbk]; ring
  unfold pairTerm at hT
  rw [ht,zero_mul,zero_sub,neg_eq_zero,hdh,hhd] at hT
  have dbR : B d r=0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hT).resolve_right
      (mul_ne_zero (neg_ne_zero.mpr hBk) dl))).resolve_right hk
  have dbS : B d s= -B d l := by linear_combination dbs-dbR
  obtain ⟨p,P⟩ := H.both_has_pureL C
  rcases P with ⟨pAr,pAs,pAk,pAl,pBs,pBk,pBl⟩
  have hFull : PairedFull A B h d g p := by
    rw [pairedFull_iff_ordered A B H.hrs H.hrk H.hrl H.hsk H.hsl H.hkl]
    constructor
    · have he : (A.submatrix ![r,s,k,l] ![h,d,g,p]).det =
          A k h*A l d*A l p := by
        rw [det_four]
        simp [Matrix.submatrix_apply,H.col,hr,hs,hl,dr,ds,dk,pAr,pAs,pAk]
        ring
      rw [he]; exact mul_ne_zero (mul_ne_zero hk dl) pAl
    · have he : (B.submatrix ![h,d,g,p] ![r,s,k,l]).det =
          δ*B h k*B d l*B p k := by
        have hhs : B h s= -B h r-B h k := by linear_combination hSum
        have hps : B p s= -B p r := by linear_combination pBs
        rw [det_four]
        simp [Matrix.submatrix_apply,H.row_r,H.row_s,H.row_k,H.row_l,hBl,dbk,dbR,dbS,pBl,hhs,hps]
        ring
      rw [he]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero H.delta_ne hBk) dbl) pBk
  have hR : (framePair A B h d).Reach k l := by
    refine ⟨?_,Or.inl (Or.inl (mul_ne_zero hk hBk))⟩
    change (A k h*A l d-A k d*A l h)*(B h k*B d l-B h l*B d k)≠0
    simp [dk,hl,hBl,dbk,mul_ne_zero_iff,hk,dl,hBk,dbl]
  have ha : (A.submatrix ![k,l,r] ![h,d,g]).det≠0 := by
    have he : (A.submatrix ![k,l,r] ![h,d,g]).det = -A k h*A l d := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,H.col,hr,hl,dr,dk]
      ring
    rw [he]; exact mul_ne_zero (neg_ne_zero.mpr hk) dl
  have hb : (B.submatrix ![h,d,g] ![k,l,r]).det≠0 := by
    have he : (B.submatrix ![h,d,g] ![k,l,r]).det = δ*B h k*B d l := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,H.row_r,H.row_k,H.row_l,hBl,dbk,dbR]
      ring
    rw [he]; exact mul_ne_zero (mul_ne_zero H.delta_ne hBk) dbl
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 H.hkl (Ne.symm H.hrk)
    (Ne.symm H.hsk) (Ne.symm H.hrl) (Ne.symm H.hsl) H.hrs hR ⟨ha,hb⟩ hFull)

/-- Both missing coordinates have a contributing atom, since AB is the
identity. -/
theorem active_at [SafeCharFour K] (hMin : MinimumFailure A B) (i : Fin 4) :
    ∃ d,A i d*B d i≠0 := by
  by_contra hn
  push_neg at hn
  have he : (A*B) i i=0 := by rw [Matrix.mul_apply]; exact Fintype.sum_eq_zero _ hn
  rw [hMin.1,Matrix.one_apply_eq] at he
  exact one_ne_zero he

theorem neutralL_inactive [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d) :
    A l d*B d l=0 := by
  by_contra hd
  have D := H.swapKL.neutralK_shape hMin (H.both_swapKL C) hdL hdR hd
  obtain ⟨h,hh⟩ := H.active_at hMin k
  have hL : H.Left h := by
    by_contra hLn
    by_cases hR : H.Right h
    · exact hh (H.right_inactive hMin C hR k)
    · exact H.neutral_missing_both_impossible hMin (H.neutralK_shape hMin C hLn hR hh) D
  obtain ⟨hAk,hBk⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨hBl,hSum,hEq,hZero⟩ := H.left_missingK hMin C hL hBk
  rcases hEq with he|he <;> rcases hZero with hz|hz
  · exact hAk (he.2.trans hz.1)
  · exact H.neutralL_leftK_cross hMin C D he.2.symm hz.1 hAk (he.1.trans hz.1) hBk hBl hSum
  · have D' : H.swapRS.swapKL.NeutralK d := ⟨D.2.1,D.1,D.2.2.1,D.2.2.2.1,
      D.2.2.2.2.1,D.2.2.2.2.2.1,by simpa [add_comm (B d s) (B d r)] using D.2.2.2.2.2.2⟩
    exact H.swapRS.neutralL_leftK_cross hMin (H.both_swapRS C) D'
      he.2.symm hz.1 hAk (he.1.trans hz.1) hBk hBl (by simpa [add_comm (B h s) (B h r)] using hSum)
  · exact hAk (he.2.trans hz.1)

theorem neutralK_inactive [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hdL : ¬H.Left d) (hdR : ¬H.Right d) :
    A k d*B d k=0 := H.swapKL.neutralL_inactive hMin (H.both_swapKL C) hdL hdR

theorem activeK_left [SafeCharFour K] (hMin : MinimumFailure A B)
    (C : H.BothCycles) {d : J} (hd : A k d*B d k≠0) : H.Left d := by
  by_contra hn
  by_cases hR : H.Right d
  · exact hd (H.right_inactive hMin C hR k)
  · exact hd (H.neutralK_inactive hMin C hn hR)

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2At.neutralK_shape
#print axioms SafeSerialFour.DenseO2At.neutralL_inactive
