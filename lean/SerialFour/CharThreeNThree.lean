import SerialFour.CharThreeScalar
import SerialFour.CharThreeInverseUnion
import SerialFour.CharThreeInverseContradiction
import SerialFour.CharThreeMissingChart
import SerialFour.TraceFreePairViable
import SerialFour.ActualClassification

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- In characteristic 3, the unique possible nonzero mixed Gram partner of
a multiply-active donor is impossible by the actual pair sum. This includes
both zero and nonzero traced donors. -/
theorem minimum_multi_all_zeroT_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J)
    {r s : Fin 4} (hrs : r≠s) (hr : A r g*B g r≠0) (hs : A s g*B g s≠0) :
    ∀ d,pairTerm (B*A) g d=0 := by
  classical
  intro h
  by_contra hn
  have hsum := gram_pairTerm_sum A B hMin.1 g
  have hReach := reachAtMostOneA_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
  have he : ∑ d : J,pairTerm (B*A) g d=pairTerm (B*A) g h := by
    apply Finset.sum_eq_single h
    · intro d _ hd
      by_contra hnd
      exact hd (multiply_active_partner_unique A B hMin hReach hrs hr hs hnd hn)
    · simp
  rw [he,CharThree.three_zero,zero_mul] at hsum
  exact hn hsum

private theorem card_support_three {x : Fin 4→K} {a b c : Fin 4}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : x a≠0) (hb : x b≠0) (hc : x c≠0) :
    3≤(support₄ x).card := by
  classical
  have hSub : ({a,b,c} : Finset (Fin 4))⊆support₄ x := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h
    · exact mem_support₄.mpr (h.symm ▸ ha)
    · exact mem_support₄.mpr (h.symm ▸ hb)
    · exact mem_support₄.mpr (h.symm ▸ hc)
  have h := Finset.card_le_card hSub
  simpa [hab,hac,hbc] using h

private theorem nonsing_inv_transpose_four
    (X : Matrix (Fin 4) (Fin 4) K) (hX : X.det≠0) :
    X.transpose⁻¹=(X⁻¹).transpose := by
  have hXt : X.transpose.det≠0 := by rwa [Matrix.det_transpose]
  have h1 : X.transpose*(X⁻¹).transpose=1 := by
    rw [←Matrix.transpose_mul,
      Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX),Matrix.transpose_one]
  calc
    _ = X.transpose⁻¹*1 := by rw [Matrix.mul_one]
    _ = X.transpose⁻¹*(X.transpose*(X⁻¹).transpose) := by rw [h1]
    _ = (X⁻¹).transpose := by
      rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul X.transpose (isUnit_iff_ne_zero.mpr hXt),
        Matrix.one_mul]

private theorem traced_dense_inverse_either
    (X Y : Matrix (Fin 4) (Fin 4) K) (hX : X.det≠0) (hY : Y.det≠0)
    (g : Fin 4) (ht : (Y*X) g g≠0) (hT : ∀ d,pairTerm (Y*X) g d=0)
    (hA : 3≤(support₄ (fun i=>X i g)).card)
    (hB : 3≤(support₄ (fun i=>Y g i)).card)
    (hDense : (∀ i,X i g≠0)∨(∀ i,Y g i≠0))
    (hDis : ∀ j : Fin 4,j≠g→∀ i,X⁻¹ j i*Y⁻¹ i j=0) : False := by
  rcases hDense with hDense|hDense
  · have hXt : X.transpose.det≠0 := by rwa [Matrix.det_transpose]
    have hYt : Y.transpose.det≠0 := by rwa [Matrix.det_transpose]
    have htt : (X.transpose*Y.transpose) g g≠0 := by
      rw [←Matrix.transpose_mul,Matrix.transpose_apply]
      exact ht
    have hTt (d : Fin 4) : pairTerm (X.transpose*Y.transpose) g d=0 := by
      rw [←Matrix.transpose_mul,pairTerm]
      simpa [pairTerm,Matrix.transpose_apply,mul_comm] using hT d
    have hDist (j : Fin 4) (hj : j≠g) (i : Fin 4) :
        Y.transpose⁻¹ j i*X.transpose⁻¹ i j=0 := by
      rw [nonsing_inv_transpose_four Y hY,nonsing_inv_transpose_four X hX,
        Matrix.transpose_apply,Matrix.transpose_apply,mul_comm]
      exact hDis j hj i
    exact traced_dense_inverse_impossible Y.transpose X.transpose hYt hXt g
      htt hTt hB hDense hDist
  · exact traced_dense_inverse_impossible X Y hX hY g ht hT hA hDense hDis

private theorem at_least_one_dense {x y : Fin 4→K}
    {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : x a*y a≠0) (hb : x b*y b≠0) (hc : x c*y c≠0)
    (hUnion : ∀ i,x i≠0∨y i≠0) :
    (∀ i,x i≠0)∨(∀ i,y i≠0) := by
  by_cases hx : ∀ i,x i≠0
  · exact Or.inl hx
  · push_neg at hx
    obtain ⟨k,hkx⟩ := hx
    have hka : k≠a := by intro h; exact ha (by rw [←h,hkx,zero_mul])
    have hkb : k≠b := by intro h; exact hb (by rw [←h,hkx,zero_mul])
    have hkc : k≠c := by intro h; exact hc (by rw [←h,hkx,zero_mul])
    have hall := four_exhaust hab (Ne.symm hac) (Ne.symm hbc) hka hkb (Ne.symm hkc)
    right
    intro i
    rcases hall i with h|h|h|h
    · exact h.symm ▸ (mul_ne_zero_iff.mp ha).2
    · exact h.symm ▸ (mul_ne_zero_iff.mp hb).2
    · exact h.symm ▸ (mul_ne_zero_iff.mp hc).2
    · exact h.symm ▸ ((hUnion k).resolve_left (by simp [hkx]))

/-- Actual full endpoint inverse contradiction, independent of the global
tight-cut or bilateral-usable lemmas. -/
theorem minimum_traced_three_full_union_impossible_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : A a g*B g a≠0) (hb : A b g*B g b≠0) (hc : A c g*B g c≠0)
    (hUnion : ∀ i,A i g≠0∨B g i≠0) : False := by
  obtain ⟨f,⟨d,hd⟩,hA,hB⟩ := gram_trace_nonzero_full_endpoint A B hMin.1 g ht
  let X := A.submatrix id f
  let Y := B.submatrix f id
  have hYX : Y*X=(B*A).submatrix f f := rfl
  have ht' : (Y*X) d d≠0 := by
    rw [hYX]
    simpa [Matrix.submatrix_apply,hd] using ht
  have hT' (i : Fin 4) : pairTerm (Y*X) d i=0 := by
    rw [hYX,pairTerm]
    simpa [pairTerm,Matrix.submatrix_apply,hd] using
      (minimum_multi_all_zeroT_charThree A B hMin g hab ha hb (f i))
  have ha' : X a d*Y d a≠0 := by simpa [X,Y,Matrix.submatrix_apply,hd] using ha
  have hb' : X b d*Y d b≠0 := by simpa [X,Y,Matrix.submatrix_apply,hd] using hb
  have hc' : X c d*Y d c≠0 := by simpa [X,Y,Matrix.submatrix_apply,hd] using hc
  have hUnion' (i : Fin 4) : X i d≠0∨Y d i≠0 := by
    simpa [X,Y,Matrix.submatrix_apply,hd] using hUnion i
  have hDis := inverse_inactive_of_three_union_charThree A B
    (minimum_noFlag A B hMin) f hA hB hab hac hbc (g:=d)
    (by simpa [hd] using ha) (by simpa [hd] using hb) (by simpa [hd] using hc)
    (by simpa [hd] using hUnion)
  exact traced_dense_inverse_either X Y hA hB d ht' hT'
    (card_support_three hab hac hbc (mul_ne_zero_iff.mp ha').1
      (mul_ne_zero_iff.mp hb').1 (mul_ne_zero_iff.mp hc').1)
    (card_support_three hab hac hbc (mul_ne_zero_iff.mp ha').2
      (mul_ne_zero_iff.mp hb').2 (mul_ne_zero_iff.mp hc').2)
    (at_least_one_dense hab hac hbc ha' hb' hc' hUnion') hDis

/-- The other possibility for a donor active on three rows: both factors
vanish at the fourth. A traced donor with all mixed Gram terms zero is
viable with any independent partner, which contradicts the three quotient
orientations. -/
theorem minimum_traced_three_missing_impossible_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    (hT : ∀ d,pairTerm (B*A) g d=0)
    (k : Fin 4) (hA : A k g=0) (hB : B g k=0)
    (hOther : ∀ i≠k,A i g*B g i≠0) : False := by
  have hExist : ∃ h : J,A k h*B h k≠0 := by
    by_contra hn
    push_neg at hn
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M k k) hMin.1
    have hzero : (A*B) k k=0 := by
      rw [Matrix.mul_apply]
      exact Fintype.sum_eq_zero _ hn
    rw [hzero,Matrix.one_apply_eq] at hh
    exact zero_ne_one hh
  obtain ⟨h,hh⟩ := hExist
  have hna : ¬∃ c : K,∀ i,A i h=c*A i g := by
    rintro ⟨c,hc⟩
    exact hh (by rw [hc k,hA,mul_zero,zero_mul])
  have hnb : ¬∃ c : K,∀ i,B h i=c*B g i := by
    rintro ⟨c,hc⟩
    exact hh (by rw [hc k,hB,mul_zero,mul_zero])
  have hne : g≠h := by
    intro he
    exact hh (by rw [←he,hA,zero_mul])
  obtain ⟨f,hg,hh',hAf,hBf⟩ :=
    traced_all_zeroT_pair_viable A B hMin.1 g h ht hT hna hnb
  obtain ⟨E⟩ := pairEndpoint_of_viable hne (show PairViable A B g h from
    ⟨f,hAf,hBf,hg,hh'⟩)
  exact hh (PairData.missing_row_not_other_active_charThree
    (E.reach_off_pair (minimum_noFlag A B hMin)) hA hB hOther)

/-- In a genuine minimum characteristic-three failure, a traced donor
cannot have three distinct active coordinates. -/
theorem minimum_traced_three_impossible_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : A a g*B g a≠0) (hb : A b g*B g b≠0) (hc : A c g*B g c≠0) : False := by
  by_cases hUnion : ∀ i,A i g≠0∨B g i≠0
  · exact minimum_traced_three_full_union_impossible_charThree A B hMin g ht
      hab hac hbc ha hb hc hUnion
  · push_neg at hUnion
    obtain ⟨k,hka,hkb⟩ := hUnion
    have hk_a : k≠a := by intro h; exact ha (by rw [←h,hka,zero_mul])
    have hk_b : k≠b := by intro h; exact hb (by rw [←h,hka,zero_mul])
    have hk_c : k≠c := by intro h; exact hc (by rw [←h,hka,zero_mul])
    have hall := four_exhaust hab (Ne.symm hac) (Ne.symm hbc) hk_a hk_b (Ne.symm hk_c)
    apply minimum_traced_three_missing_impossible_charThree A B hMin g ht
      (minimum_multi_all_zeroT_charThree A B hMin g hab ha hb) k hka hkb
    intro i hi
    rcases hall i with h|h|h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
    · exact h.symm ▸ hc
    · exact False.elim (hi h)

end
end SerialFour
#print axioms SerialFour.minimum_multi_all_zeroT_charThree
#print axioms SerialFour.minimum_traced_three_impossible_charThree
