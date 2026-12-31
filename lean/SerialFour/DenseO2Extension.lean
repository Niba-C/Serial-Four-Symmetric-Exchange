import SerialFour.DenseO2Shape
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DetFour

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem minimum_N_dense_elsewhere_zero_both_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (g : J) (k : Fin 4) (ht : (B*A) g g≠0)
    (hAk : A k g=0) (hBk : B g k=0) (hA : ∀ i≠k,A i g≠0) : False := by
  obtain ⟨r,hrA,hrB⟩ := nonzero_trace_isActive A B ht
  obtain ⟨_,⟨s,hsr,hsB⟩⟩ := minimum_no_pure_active A B hMin hrA hrB
  have hsk : s≠k := fun he=>hsB (he.symm ▸ hBk)
  have hrs : r≠s := Ne.symm hsr
  obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht hrs
    (mul_ne_zero hrA hrB) (mul_ne_zero (hA s hsk) hsB)
  obtain ⟨i,j,_,_,_,_,_,hiA,_,_,hjB,_,_,_,_,hall⟩ := hp.witness
  rcases hall k with he|he|he|he
  · exact hrA (he ▸ hAk)
  · exact hsB (he ▸ hBk)
  · exact hiA (he ▸ hAk)
  · exact hjB (he ▸ hBk)

namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

theorem extension_iff [CharP K 3] {h p d : J} (P : DenseCyclePattern A B h p r s k l) :
    PairedFull A B g h p d ↔
      A s d-A k d≠0 ∧ B d r+B d s+B d l≠0 := by
  rw [pairedFull_iff_ordered A B H.hrs H.hrk H.hrl H.hsk H.hsl H.hkl]
  have ha : (A.submatrix ![r,s,k,l] ![g,h,p,d]).det =
      A l p*(A s h-A r h)*(A s d-A k d) := by
    rw [det_four]
    simp [Matrix.submatrix_apply,H.col,P.pA_r,P.pA_s,P.pA_k,P.hA_k,P.hA_l]
    ring
  have hb : (B.submatrix ![g,h,p,d] ![r,s,k,l]).det =
      -δ*B p k*B h l*(B d r+B d s+B d l) := by
    have hps : B p s= -B p r := by linear_combination P.pB_r_s
    have hhs : B h s= -B h r-B h l := by linear_combination P.hB_sum
    rw [det_four]
    simp [Matrix.submatrix_apply,H.row_r,H.row_s,H.row_k,H.row_l,P.hB_k,P.pB_l,hps,hhs]
    ring
  rw [ha,hb]
  simp [mul_ne_zero_iff,P.pA_l,sub_ne_zero.mpr (Ne.symm P.hA_diff),H.delta_ne,P.pB_k,P.hB_l]

/-- A full extension cannot have its row factor nonzero at the opposite
missing coordinate k. Otherwise an explicit g,d,h,p serial chain exists. -/
theorem extension_row_k_zero [CharP K 3] (hMin : MinimumFailure A B)
    {h p d : J} (P : DenseCyclePattern A B h p r s k l)
    (hFull : PairedFull A B g h p d) : B d k=0 := by
  by_contra hn
  obtain ⟨hf,hG⟩ := (H.extension_iff P).mp hFull
  have hR : (framePair A B g d).Reach s k := by
    refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,H.col,H.row_s,H.delta_ne]))⟩
    change (A s g*A k d-A s d*A k g)*(B g s*B d k-B g k*B d s)≠0
    rw [H.col,H.col,H.row_s,H.row_k,one_mul,mul_one,zero_mul,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hf)))
      (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) hn)
  have ha : (A.submatrix ![s,k,l] ![g,d,h]).det≠0 := by
    rw [triple_detA_dense _ _ _ _ _ _ _ H.col,P.hA_k,P.hA_l,sub_self,zero_mul,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hf))) (sub_ne_zero.mpr P.hA_diff)
  have hb : (B.submatrix ![g,d,h] ![s,k,l]).det≠0 := by
    rw [triple_detB_pure _ _ _ _ _ _ _ H.row_k H.row_l,H.row_s,P.hB_k,mul_zero,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr H.delta_ne) (mul_ne_zero hn P.hB_l)
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 H.hsk H.hsl (Ne.symm H.hrs)
    H.hkl (Ne.symm H.hrk) (Ne.symm H.hrl) hR ⟨ha,hb⟩ (pairedFull_first_last_middle hFull))

theorem extension_equal_active [CharP K 3] (hMin : MinimumFailure A B)
    {h p d : J} (P : DenseCyclePattern A B h p r s k l)
    (hFull : PairedFull A B g h p d) : A r d=A s d := by
  have hBk := H.extension_row_k_zero hMin P hFull
  have h := (H.extension_iff P).mp hFull
  have hdg : (B*A) d g≠0 := by simpa [H.incoming,hBk] using h.2
  have hgd := (mul_eq_zero.mp (H.no_recip hMin d)).resolve_right hdg
  rw [H.out] at hgd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgd).resolve_left H.delta_ne)

/-- The full extension is inactive at l. The two explicit serial chains
eliminate nonzero column k, then unequal column l; the remaining traced
atom would be dense away from its common zero. -/
theorem extension_inactive_l [CharP K 3] (hMin : MinimumFailure A B)
    {h p d : J} (P : DenseCyclePattern A B h p r s k l)
    (hFull : PairedFull A B g h p d) : A l d*B d l=0 := by
  by_contra hn
  obtain ⟨haL,hbL⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hf,hG⟩ := (H.extension_iff P).mp hFull
  have hBk := H.extension_row_k_zero hMin P hFull
  have hEq := H.extension_equal_active hMin P hFull
  have hAk : A k d=0 := by
    by_contra hne
    have hR : (framePair A B d p).Reach l k := by
      refine ⟨?_,Or.inl (Or.inl hn)⟩
      change (A l d*A k p-A l p*A k d)*(B d l*B p k-B d k*B p l)≠0
      rw [P.pA_k,P.pB_l,hBk,mul_zero,mul_zero,zero_sub,sub_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero P.pA_l hne)) (mul_ne_zero hbL P.pB_k)
    have ha : (A.submatrix ![l,k,s] ![d,p,g]).det≠0 := by
      have he : (A.submatrix ![l,k,s] ![d,p,g]).det=A l p*(A s d-A k d) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,H.col,P.pA_k,P.pA_s]
        ring
      rw [he]
      exact mul_ne_zero P.pA_l hf
    have hb : (B.submatrix ![d,p,g] ![l,k,s]).det≠0 := by
      have he : (B.submatrix ![d,p,g] ![l,k,s]).det= -δ*B d l*B p k := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,H.row_s,H.row_k,H.row_l,P.pB_l,hBk]
        ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) hbL) P.pB_k
    exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 (Ne.symm H.hkl) (Ne.symm H.hsl)
      (Ne.symm H.hrl) (Ne.symm H.hsk) (Ne.symm H.hrk) (Ne.symm H.hrs)
      hR ⟨ha,hb⟩ (pairedFull_last_third_first hFull))
  have hAs : A s d≠0 := by simpa [hAk] using hf
  have hAl : A l d=A s d := by
    by_contra he
    have hR : (framePair A B g d).Reach s l := by
      refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,H.col,H.row_s,H.delta_ne]))⟩
      change (A s g*A l d-A s d*A l g)*(B g s*B d l-B g l*B d s)≠0
      simp [H.col,H.row_s,H.row_l,sub_ne_zero.mpr he,H.delta_ne,hbL]
    have ha : (A.submatrix ![s,l,k] ![g,d,p]).det≠0 := by
      rw [triple_detA_dense _ _ _ _ _ _ _ H.col,P.pA_s,P.pA_k,sub_self,sub_zero,
        mul_zero,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero P.pA_l (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hf))))
    have hb : (B.submatrix ![g,d,p] ![s,l,k]).det≠0 := by
      rw [triple_detB_pure _ _ _ _ _ _ _ H.row_l H.row_k,H.row_s,hBk,P.pB_l,mul_zero,sub_zero]
      exact mul_ne_zero (neg_ne_zero.mpr H.delta_ne) (mul_ne_zero hbL P.pB_k)
    exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 H.hsl H.hsk (Ne.symm H.hrs)
      (Ne.symm H.hkl) (Ne.symm H.hrl) (Ne.symm H.hrk) hR ⟨ha,hb⟩
      (pairedFull_first_last_third hFull))
  have ht : (B*A) d d≠0 := by
    have he : (B*A) d d=A s d*(B d r+B d s+B d l) := by
      rw [Matrix.mul_apply,H.sum,hEq,hAk,hAl]
      ring
    rw [he]
    exact mul_ne_zero hAs hG
  exact minimum_N_dense_elsewhere_zero_both_impossible A B hMin d k ht hAk hBk (fun i hi=>by
    rcases H.coincident_or_distinct i with he|he|he|he
    · simpa [he,hEq] using hAs
    · exact he.symm ▸ hAs
    · exact False.elim (hi he)
    · simpa [he,hAl] using hAs)

/-- Every full extension of the fixed directed cycle is a pure missing
column on k, with its row factor zero at k. -/
theorem extension_pure [CharP K 3] (hMin : MinimumFailure A B)
    {h p d : J} (P : DenseCyclePattern A B h p r s k l)
    (hFull : PairedFull A B g h p d) :
    A r d=0 ∧ A s d=0 ∧ A k d≠0 ∧ A l d=0 ∧ B d k=0 := by
  obtain ⟨hf,hG⟩ := (H.extension_iff P).mp hFull
  have hBk := H.extension_row_k_zero hMin P hFull
  have hEq := H.extension_equal_active hMin P hFull
  have hIn := H.extension_inactive_l hMin P hFull
  have hEqL : A l d=A s d := by
    by_contra hn
    have hgh : (B*A) g h≠0 := by rw [H.out]; exact mul_ne_zero H.delta_ne (sub_ne_zero.mpr P.hA_diff)
    have hhd : (B*A) h d≠0 := by
      have he : (B*A) h d=B h l*(A l d-A s d) := by
        rw [Matrix.mul_apply,H.sum,hEq,P.hB_k]
        linear_combination A s d*P.hB_sum
      rw [he]
      exact mul_ne_zero P.hB_l (sub_ne_zero.mpr hn)
    have hdg : (B*A) d g≠0 := by simpa [H.incoming,hBk] using hG
    rcases H.cycle_pattern hMin hgh hhd hdg with H'|H'|H'|H'
    · exact hf (by rw [H'.pA_s,H'.pA_k,sub_self])
    · exact hn (by rw [H'.pA_k,H'.pA_s])
    · exact hf (by rw [H'.pA_r,H'.pA_k,sub_self])
    · exact hn (by rw [H'.pA_k,H'.pA_r])
  have hAs : A s d=0 := by
    by_contra hn
    have hBl : B d l=0 := by rw [hEqL] at hIn; exact (mul_eq_zero.mp hIn).resolve_left hn
    have ht : (B*A) d d≠0 := by
      have he : (B*A) d d=A s d*(B d r+B d s+B d l) := by
        rw [Matrix.mul_apply,H.sum,hEq,hEqL,hBk]
        ring
      rw [he]
      exact mul_ne_zero hn hG
    by_cases hk : A k d=0
    · exact minimum_N_dense_elsewhere_zero_both_impossible A B hMin d k ht hk hBk (fun i hi=>by
        rcases H.coincident_or_distinct i with h|h|h|h
        · simpa [h,hEq] using hn
        · exact h.symm ▸ hn
        · exact False.elim (hi h)
        · simpa [h,hEqL] using hn)
    · obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d ht).1
      rcases H.coincident_or_distinct i with h|h|h|h
      · exact hn (by simpa [h,hEq] using hi)
      · exact hn (h ▸ hi)
      · exact hk (h ▸ hi)
      · exact hn (by simpa [h,hEqL] using hi)
  exact ⟨hEq.trans hAs,hAs,fun hz=>hf (by rw [hAs,hz,sub_self]),hEqL.trans hAs,hBk⟩

end DenseO2At
end
end SerialFour

#print axioms SerialFour.DenseO2At.extension_iff
#print axioms SerialFour.DenseO2At.extension_pure
