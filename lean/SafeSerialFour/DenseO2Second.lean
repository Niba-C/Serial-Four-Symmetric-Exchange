import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Extension

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Each of the two actual columns has at most one zero coordinate, so
the exact senior reachable patterns (one column has support at most two)
exclude reachability for a nonzero Gram pair. -/
theorem no_reach_both_columns_three [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g h : J} (hT : pairTerm (B*A) g h≠0)
    (hg : ∀ i j,A i g=0→A j g=0→i=j)
    (hh : ∀ i j,A i h=0→A j h=0→i=j) :
    ∀ i j, ¬(framePair A B g h).Reach i j := by
  intro i j hr
  obtain ⟨e,hShape⟩ := senior_reachable_shape_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
    hT ⟨i,j,hr⟩
  let C := (framePair A B g h).rowPerm e
  have ha (i j : Fin 4) (hi : C.a i=0) (hj : C.a j=0) : i=j :=
    e.injective (hg (e i) (e j) hi hj)
  have hc (i j : Fin 4) (hi : C.c i=0) (hj : C.c j=0) : i=j :=
    e.injective (hh (e i) (e j) hi hj)
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
    C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport at hShape
  rcases hShape with H|H|H|H
  · have he := hc 0 2 H.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2.1
    omega
  · have he := ha 0 2 H.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2.1
    omega
  · have he := ha 2 3 H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.1
    omega
  · have he := hc 2 3 H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.1
    omega

namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

def Left (_H : DenseO2At A B g r s k l δ) (d : J) : Prop := A r d≠A s d
def Right (_H : DenseO2At A B g r s k l δ) (d : J) : Prop := (B*A) d g≠0

theorem right_equal_active [SafeCharFour K] (hMin : MinimumFailure A B) {d : J}
    (hd : H.Right d) : A r d=A s d := by
  have hz := (mul_eq_zero.mp (H.no_recip hMin d)).resolve_right hd
  rw [H.out] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left H.delta_ne)

theorem left_sum_row_zero [SafeCharFour K] (hMin : MinimumFailure A B) {d : J}
    (hd : H.Left d) : B d r+B d s+B d k+B d l=0 := by
  have h : (B*A) g d≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr hd)
  have hz := (mul_eq_zero.mp (H.no_recip hMin d)).resolve_left h
  rw [H.incoming] at hz
  exact hz

/-- A cycle predecessor has its column pure on one of the missing
coordinates, in either active-row orientation. -/
def PureK (_H : DenseO2At A B g r s k l δ) (d : J) : Prop :=
  A r d=0∧A s d=0∧A k d≠0∧A l d=0∧B d r+B d s=0∧B d k=0∧B d l≠0

def PureL (_H : DenseO2At A B g r s k l δ) (d : J) : Prop :=
  A r d=0∧A s d=0∧A k d=0∧A l d≠0∧B d r+B d s=0∧B d k≠0∧B d l=0

theorem cycle_predecessor [SafeCharFour K] (hMin : MinimumFailure A B) {h p : J}
    (hgh : (B*A) g h≠0) (hhp : (B*A) h p≠0) (hpg : (B*A) p g≠0) :
    H.PureK p∨H.PureL p := by
  rcases H.cycle_pattern hMin hgh hhp hpg with P|P|P|P
  · exact Or.inr ⟨P.pA_r,P.pA_s,P.pA_k,P.pA_l,P.pB_r_s,P.pB_k,P.pB_l⟩
  · exact Or.inl ⟨P.pA_r,P.pA_s,P.pA_l,P.pA_k,P.pB_r_s,P.pB_l,P.pB_k⟩
  · exact Or.inr ⟨P.pA_s,P.pA_r,P.pA_k,P.pA_l,by simpa [add_comm] using P.pB_r_s,P.pB_k,P.pB_l⟩
  · exact Or.inl ⟨P.pA_s,P.pA_r,P.pA_l,P.pA_k,by simpa [add_comm] using P.pB_r_s,P.pB_l,P.pB_k⟩

theorem left_to_right [SafeCharFour K] (hMin : MinimumFailure A B) {h p : J}
    (hL : H.Left h) (hR : H.Right p) :
    (B*A) h p=B h k*(A k p-A s p)+B h l*(A l p-A s p) := by
  have hsum := H.left_sum_row_zero hMin hL
  rw [Matrix.mul_apply,H.sum,H.right_equal_active hMin hR]
  linear_combination A s p*hsum

/-- Initial chosen cycle and its full extension force a second cycle
in the opposite missing-coordinate orientation. The exceptional pure-row
atom is derived directly from the identity, not assumed. -/
theorem force_other_left [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p q : J} (P : DenseCyclePattern A B h p r s k l)
    (hFull : PairedFull A B g h p q) :
    ∃ d,H.Left d∧B d k≠0 := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨hqAr,hqAs,hqAk,hqAl,hqBk⟩ := H.extension_pure hMin P hFull
  have hqG := (H.extension_iff P).mp hFull |>.2
  have hqR : H.Right q := by
    unfold Right
    simpa [H.incoming,hqBk] using hqG
  have hhL : H.Left h := P.hA_diff
  have hhG : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr P.hA_diff)
  have hrd0 {d : J} (hR : H.Right d) (hAl : A l d≠A s d) : H.PureL d := by
    have hhd : (B*A) h d≠0 := by
      rw [H.left_to_right hMin hhL hR,P.hB_k,zero_mul,zero_add]
      exact mul_ne_zero P.hB_l (sub_ne_zero.mpr hAl)
    rcases H.cycle_predecessor hMin hhG hhd hR with h|h
    · exact False.elim (hAl (h.2.2.2.1.trans h.2.1.symm))
    · exact h
  have exceptional (d : J) (hf : A s d≠A k d) (hBk : B d k≠0) :
      A r d=A s d ∧ A k d=0 ∧ A l d=A s d ∧ A s d≠0 ∧
      B d r=0 ∧ B d s=0 ∧ B d l=0 := by
    have hG : B d r+B d s+B d l=0 := by
      by_contra hh
      exact hBk (H.extension_row_k_zero hMin P ((H.extension_iff P).mpr ⟨sub_ne_zero.mpr hf,hh⟩))
    have hR : H.Right d := by
      unfold Right
      rw [H.incoming]
      have he : B d r+B d s+B d k+B d l=B d k := by linear_combination hG
      rw [he]
      exact hBk
    have hAr := H.right_equal_active hMin hR
    have hAl : A l d=A s d := by
      by_contra hne
      have hh := hrd0 hR hne
      exact hf (hh.2.1.trans hh.2.2.1.symm)
    have hTrace : (B*A) d d=A k d*B d k := by
      rw [Matrix.mul_apply,H.sum,hAr,hAl]
      linear_combination A s d*hG
    have hAk : A k d=0 := by
      by_contra hne
      have ht : (B*A) d d≠0 := by rw [hTrace]; exact mul_ne_zero hne hBk
      by_cases hz : A s d=0
      · obtain ⟨⟨i,hik,hi⟩,_⟩ := minimum_no_pure_active A B hMin hne hBk
        rcases H.coincident_or_distinct i with h|h|h|h
        · exact hi (by rw [h,hAr,hz])
        · exact hi (h.symm ▸ hz)
        · exact hik h
        · exact hi (by rw [h,hAl,hz])
      · obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d ht).1
        rcases H.coincident_or_distinct i with h|h|h|h
        · exact hz (by simpa [h,hAr] using hi)
        · exact hz (h ▸ hi)
        · exact hne (h ▸ hi)
        · exact hz (by simpa [h,hAl] using hi)
    have hAs : A s d≠0 := fun hz=>hf (hz.trans hAk.symm)
    have ht : (B*A) d d=0 := by rw [hTrace,hAk,zero_mul]
    have hInactive : ∀ i,A i d*B d i=0 := by
      intro i
      by_contra hi
      have hpair := minimum_zero_trace_active_all_pair_zero A B hMin d ht ⟨i,hi⟩ q
      have hdq : (B*A) d q≠0 := by
        rw [Matrix.mul_apply,H.sum,hqAr,hqAs,hqAl]
        simpa using mul_ne_zero hBk hqAk
      have hqd : (B*A) q d≠0 := by
        have he : (B*A) q d=A s d*(B q r+B q s+B q l) := by
          rw [Matrix.mul_apply,H.sum,hAr,hAl,hqBk]
          ring
        rw [he]
        exact mul_ne_zero hAs hqG
      unfold pairTerm at hpair
      rw [ht,zero_mul,zero_sub,neg_eq_zero] at hpair
      exact mul_ne_zero hdq hqd hpair
    exact ⟨hAr,hAk,hAl,hAs,(mul_eq_zero.mp (hInactive r)).resolve_left (hAr.symm ▸ hAs),
      (mul_eq_zero.mp (hInactive s)).resolve_left hAs,
      (mul_eq_zero.mp (hInactive l)).resolve_left (hAl.symm ▸ hAs)⟩
  -- The identity guarantees an exceptional atom; only existence, not
  -- minimality or its exact coefficient, is required here.
  obtain ⟨q0,hq0f,hq0Bk⟩ : ∃ d,A s d≠A k d∧B d k≠0 := by
    by_contra hz
    push_neg at hz
    have he : (A*B) s k-(A*B) k k=0 := by
      rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
      apply Fintype.sum_eq_zero
      intro d
      by_cases hh : A s d=A k d
      · simp [hh]
      · simp [hz d hh]
    rw [hMin.1,Matrix.one_apply_ne H.hsk,Matrix.one_apply_eq,zero_sub] at he
    exact neg_ne_zero.mpr one_ne_zero he
  obtain ⟨q0Ar,q0Ak,q0Al,q0As,q0Br,q0Bs,q0Bl⟩ := exceptional q0 hq0f hq0Bk
  obtain ⟨d,hdAk,hdBk⟩ : ∃ d,A k d≠0∧B d k≠0 := by
    have hd : (A*B) k k≠0 := by rw [hMin.1,Matrix.one_apply_eq]; exact one_ne_zero
    by_contra hn
    push_neg at hn
    apply hd
    rw [Matrix.mul_apply]
    exact Fintype.sum_eq_zero _ (fun d=>by
      by_cases h : A k d=0
      · simp [h]
      · simp [hn d h])
  have hAs : A s d=A k d := by
    by_contra hf
    exact hdAk (exceptional d hf hdBk).2.1
  have hAs' : A s d≠0 := hAs.symm ▸ hdAk
  have hdX : (B*A) d g=0 := by
    by_contra hR
    have hAr := H.right_equal_active hMin hR
    have hAl : A l d=A s d := by
      by_contra he
      exact hAs' (hrd0 hR he).2.1
    have ht : (B*A) d d≠0 := by
      have he : (B*A) d d=A s d*(B*A) d g := by
        rw [Matrix.mul_apply,H.incoming,H.sum,hAr,hAl,←hAs]
        ring
      rw [he]
      exact mul_ne_zero hAs' hR
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d ht).1
    rcases H.coincident_or_distinct i with h|h|h|h
    · exact hAs' (by simpa [h,hAr] using hi)
    · exact hAs' (h ▸ hi)
    · exact hdAk (h ▸ hi)
    · exact hAs' (by simpa [h,hAl] using hi)
  have hAr : A r d=A s d := by
    by_contra he
    exact hdBk (hn d he)
  have hdq0 : (B*A) d q0≠0 := by
    have he : (B*A) d q0 = -A s q0*B d k := by
      rw [Matrix.mul_apply,H.sum,q0Ar,q0Ak,q0Al]
      rw [H.incoming] at hdX
      linear_combination A s q0*hdX
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr q0As) hdBk
  have hq0d : (B*A) q0 d≠0 := by
    rw [Matrix.mul_apply,H.sum,q0Br,q0Bs,q0Bl]
    simpa using mul_ne_zero hq0Bk hdAk
  have hdTrace : (B*A) d d≠0 := by
    intro hz
    have he := minimum_zero_trace_active_all_pair_zero A B hMin d hz ⟨k,mul_ne_zero hdAk hdBk⟩ q0
    unfold pairTerm at he
    rw [hz,zero_mul,zero_sub,neg_eq_zero] at he
    exact mul_ne_zero hdq0 hq0d he
  have hAl : A l d=0 := by
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d hdTrace).1
    rcases H.coincident_or_distinct i with h|h|h|h
    · exact False.elim (hAs' (by simpa [h,hAr] using hi))
    · exact False.elim (hAs' (h ▸ hi))
    · exact False.elim (hdAk (h ▸ hi))
    · exact h ▸ hi
  have hT : pairTerm (B*A) d q0≠0 := by
    have ht : (B*A) q0 q0=0 := by
      rw [Matrix.mul_apply,H.sum,q0Ak,q0Br,q0Bs,q0Bl]
      ring
    unfold pairTerm
    simpa [ht] using mul_ne_zero hdq0 hq0d
  have hZeroD (i j : Fin 4) (hi : A i d=0) (hj : A j d=0) : i=j := by
    have hh (i : Fin 4) (hi : A i d=0) : i=l := by
      rcases H.coincident_or_distinct i with h|h|h|h
      · exact False.elim (hAs' (by simpa [h,hAr] using hi))
      · exact False.elim (hAs' (h ▸ hi))
      · exact False.elim (hdAk (h ▸ hi))
      · exact h
    exact (hh i hi).trans (hh j hj).symm
  have hZeroQ (i j : Fin 4) (hi : A i q0=0) (hj : A j q0=0) : i=j := by
    have hh (i : Fin 4) (hi : A i q0=0) : i=k := by
      rcases H.coincident_or_distinct i with h|h|h|h
      · exact False.elim (q0As (by simpa [h,q0Ar] using hi))
      · exact False.elim (q0As (h ▸ hi))
      · exact h
      · exact False.elim (q0As (by simpa [h,q0Al] using hi))
    exact (hh i hi).trans (hh j hj).symm
  have hNR := no_reach_both_columns_three A B hMin hT hZeroD hZeroQ
  have hT' : (framePair A B d q0).gramDet≠0 := by rw [framePair_gram]; exact hT
  have hz := PairData.crossing_zero_of_active_of_noReach hNR hT' (k:=k)
    (Or.inl (mul_ne_zero hdAk hdBk))
  exact mul_ne_zero hdAk hq0Bk hz.1

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.no_reach_both_columns_three
#print axioms SafeSerialFour.DenseO2At.force_other_left
