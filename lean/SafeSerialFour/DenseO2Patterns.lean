import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Cycle

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem sum_four_distinct (v : Fin 4→K) {r s k l : Fin 4}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l) :
    (∑ i,v i)=v r+v s+v k+v l := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
  rw [←Equiv.sum_comp e v,Fin.sum_univ_four,he0,he1,he2,he3]

theorem triple_row_swap_last [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k : Fin 4} {g h p : J} (hp : PairedTriple A B i j k g h p) :
    PairedTriple A B i k j g h p := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha : (A.submatrix ![i,j,k] ![g,h,p]).submatrix e id = A.submatrix ![i,k,j] ![g,h,p] := by
    ext r c
    fin_cases r <;> rfl
  have hb : (B.submatrix ![g,h,p] ![i,j,k]).submatrix id e = B.submatrix ![g,h,p] ![i,k,j] := by
    ext r c
    fin_cases c <;> rfl
  exact ⟨ha ▸ (row_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (col_perm_det_ne_zero _ e).mpr hp.2⟩

theorem triple_label_swap_last [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k : Fin 4} {g h p : J} (hp : PairedTriple A B i j k g h p) :
    PairedTriple A B i j k g p h := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha : (A.submatrix ![i,j,k] ![g,h,p]).submatrix id e = A.submatrix ![i,j,k] ![g,p,h] := by
    ext r c
    fin_cases c <;> rfl
  have hb : (B.submatrix ![g,h,p] ![i,j,k]).submatrix e id = B.submatrix ![g,p,h] ![i,j,k] := by
    ext r c
    fin_cases r <;> rfl
  exact ⟨ha ▸ (col_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (row_perm_det_ne_zero _ e).mpr hp.2⟩

theorem full_label_swap_middle [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h p q : J} (hp : PairedFull A B g h p q) : PairedFull A B g p h q := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have ha : (A.submatrix id ![g,h,p,q]).submatrix id e = A.submatrix id ![g,p,h,q] := by
    ext r c
    fin_cases c <;> rfl
  have hb : (B.submatrix ![g,h,p,q] id).submatrix e id = B.submatrix ![g,p,h,q] id := by
    ext r c
    fin_cases r <;> rfl
  exact ⟨ha ▸ (col_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (row_perm_det_ne_zero _ e).mpr hp.2⟩

/-- Nonzero triple Gram minor ensures a paired complementary row triple
inside any fixed full endpoint on those three labels and an extending fourth. -/
theorem pairedTriple_exists_of_full [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h p q : J} (hFull : PairedFull A B g h p q)
    (hT : tripleTerm (B*A) g h p≠0) :
    ∃ i : Fin 4,PairedTriple A B (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) g h p := by
  let f₀ : Fin 4→J := ![g,h,p,q]
  let X := A.submatrix id f₀
  let Y := B.submatrix f₀ id
  let C := Y*X
  have hX : X.det≠0 := hFull.1
  have hY : Y.det≠0 := hFull.2
  have hC : C.det≠0 := by rw [Matrix.det_mul]; exact mul_ne_zero hY hX
  have hPr : (C.submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove).det≠0 := by
    rw [Matrix.det_fin_three]
    change tripleTerm (B*A) g h p≠0
    exact hT
  have hInv := (inverse_entry_ne_zero_iff C hC (Fin.last 3) (Fin.last 3)).mpr hPr
  rw [Matrix.mul_inv_rev,Matrix.mul_apply] at hInv
  obtain ⟨i,hi⟩ : ∃ i,X⁻¹ (Fin.last 3) i*Y⁻¹ i (Fin.last 3)≠0 := by
    by_contra hn
    push_neg at hn
    exact hInv (Fintype.sum_eq_zero _ hn)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hi
  have hA := (inverse_entry_ne_zero_iff X hX (Fin.last 3) i).mp ha
  have hB := (inverse_entry_ne_zero_iff Y hY i (Fin.last 3)).mp hb
  have heA : X.submatrix i.succAbove (Fin.last 3).succAbove =
      A.submatrix ![i.succAbove 0,i.succAbove 1,i.succAbove 2] ![g,h,p] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have heB : Y.submatrix (Fin.last 3).succAbove i.succAbove =
      B.submatrix ![g,h,p] ![i.succAbove 0,i.succAbove 1,i.succAbove 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  exact ⟨i,heA ▸ hA,heB ▸ hB⟩

/-- Convenient exact support and Gram conditions for a cycle in the
dense-column O2 case. Active rows r,s are opposite; k,l are missing
in the row factor. -/
structure DenseCyclePattern (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (h p : J) (r s k l : Fin 4) : Prop where
  hA_diff : A r h≠A s h
  hA_k : A k h=A s h
  hA_l : A l h=A r h
  hB_k : B h k=0
  hB_l : B h l≠0
  hB_sum : B h r+B h s+B h l=0
  pA_r : A r p=0
  pA_s : A s p=0
  pA_k : A k p=0
  pA_l : A l p≠0
  pB_r_s : B p r+B p s=0
  pB_k : B p k≠0
  pB_l : B p l=0

/-- Algebraic determinant identities for a 3-row minor beginning with a
dense unit column, or a row supported only on its first coordinate. -/
theorem triple_detA_dense (A : Matrix (Fin 4) J K) (r k l : Fin 4) (g h p : J)
    (hg : ∀ i,A i g=1) :
    (A.submatrix ![r,k,l] ![g,h,p]).det =
      (A k h-A r h)*(A l p-A r p)-(A k p-A r p)*(A l h-A r h) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply,hg]
  ring

theorem triple_detB_pure (B : Matrix J (Fin 4) K) (r k l : Fin 4) (g h p : J)
    (hk : B g k=0) (hl : B g l=0) :
    (B.submatrix ![g,h,p] ![r,k,l]).det =
      B g r*(B h k*B p l-B h l*B p k) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply,hk,hl]
  ring

set_option maxHeartbeats 1000000 in
/-- A reached singleton followed by a compatible pair in a feasible
triple is impossible in a failed full endpoint; its two residual atoms
therefore have opposite monomial orientations. -/
theorem dense_cycle_residual_cross [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hNo : ¬SerialFlag A B) {g h p q : J} {r s k l : Fin 4}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hg : ∀ i,A i g=1) (hBr : B g r≠0) (hBk : B g k=0) (hBl : B g l=0)
    (h3 : PairedTriple A B r k l g h p) (h4 : PairedFull A B g h p q) :
    (A k h≠A r h ∧ A l h=A r h ∧ B h k=0 ∧ B h l≠0 ∧
      A k p=A r p ∧ A l p≠A r p ∧ B p k≠0 ∧ B p l=0)∨
    (A l h≠A r h ∧ A k h=A r h ∧ B h l=0 ∧ B h k≠0 ∧
      A l p=A r p ∧ A k p≠A r p ∧ B p l≠0 ∧ B p k=0) := by
  let ar : Matrix (Fin 2) (Fin 2) K := fun i j=> A (![k,l] i) (![h,p] j)-A r (![h,p] j)
  let br : Matrix (Fin 2) (Fin 2) K := fun i j=> B (![h,p] i) (![k,l] j)
  have hAr : ar.det≠0 := by
    have he := h3.1
    rw [triple_detA_dense A r k l g h p hg] at he
    rw [Matrix.det_fin_two]
    exact he
  have hBrDet : br.det≠0 := by
    have he := h3.2
    rw [triple_detB_pure B r k l g h p hBk hBl] at he
    rw [Matrix.det_fin_two]
    exact (mul_ne_zero_iff.mp he).2
  have hC : Compatible2 ar br 0 1 := by
    exact ⟨by simpa [detA2,Matrix.det_fin_two] using hAr,
      by simpa [detB2,Matrix.det_fin_two] using hBrDet⟩
  have hp0 : ¬IsActive ar br 0 := by
    rintro ⟨i,ha,hb⟩
    fin_cases i
    · have hR : (framePair A B g h).Reach r k := by
        refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,hg,hBr]))⟩
        unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
        simp [hg,hBk,hBr]
        exact ⟨ha,hb⟩
      exact hNo (serialFlag_of_reached_chain4 hrk hrl hrs hkl (Ne.symm hsk) (Ne.symm hsl) hR h3 h4)
    · have hR : (framePair A B g h).Reach r l := by
        refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,hg,hBr]))⟩
        unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
        simp [hg,hBl,hBr]
        exact ⟨ha,hb⟩
      exact hNo (serialFlag_of_reached_chain4 hrl hrk hrs (Ne.symm hkl) (Ne.symm hsl) (Ne.symm hsk)
        hR (triple_row_swap_last h3) h4)
  have hp1 : ¬IsActive ar br 1 := by
    rintro ⟨i,ha,hb⟩
    fin_cases i
    · have hR : (framePair A B g p).Reach r k := by
        refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,hg,hBr]))⟩
        unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
        simp [hg,hBk,hBr]
        exact ⟨ha,hb⟩
      exact hNo (serialFlag_of_reached_chain4 hrk hrl hrs hkl (Ne.symm hsk) (Ne.symm hsl)
        hR (triple_label_swap_last h3) (full_label_swap_middle h4))
    · have hR : (framePair A B g p).Reach r l := by
        refine ⟨?_,Or.inl (Or.inl (by simp [PairData.alpha,framePair,hg,hBr]))⟩
        unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
        simp [hg,hBl,hBr]
        exact ⟨ha,hb⟩
      exact hNo (serialFlag_of_reached_chain4 hrl hrk hrs (Ne.symm hkl) (Ne.symm hsl) (Ne.symm hsk)
        hR (triple_label_swap_last (triple_row_swap_last h3)) (full_label_swap_middle h4))
  rcases inactive2_offdiag (compatible2_bilateral_left hC) hp0 with hh|hh
  · have hp : Off10 ar br 1 := by
      rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hC)) hp1 with h|h
      · exact False.elim (hC.1 (by simp [detA2,hh.2.1,h.2.1]))
      · exact h
    left
    exact ⟨sub_ne_zero.mp hh.1,sub_eq_zero.mp hh.2.1,hh.2.2.1,hh.2.2.2,
      sub_eq_zero.mp hp.1,sub_ne_zero.mp hp.2.1,hp.2.2.1,hp.2.2.2⟩
  · have hp : Off01 ar br 1 := by
      rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hC)) hp1 with h|h
      · exact h
      · exact False.elim (hC.1 (by simp [detA2,hh.1,h.1]))
    right
    exact ⟨sub_ne_zero.mp hh.2.1,sub_eq_zero.mp hh.1,hh.2.2.2,hh.2.2.1,
      sub_eq_zero.mp hp.2.1,sub_ne_zero.mp hp.1,hp.2.2.2,hp.2.2.1⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.pairedTriple_exists_of_full
#print axioms SafeSerialFour.dense_cycle_residual_cross
