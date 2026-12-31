import SerialFour.CharThreeRankOneDispatch
import SerialFour.CharThreeResidualProjection
import SerialFour.CharThreeNThree
import SerialFour.CharThreeScalar

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- Actual minimum traced donor cannot have all mixed principal
two-minors zero in characteristic three. Full viability is recovered
before using the residual support theorem. -/
theorem minimum_traced_all_zeroT_impossible_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    (hT : ∀d,pairTerm (B*A) g d=0) : False := by
  obtain ⟨i,ha,hb⟩ := nonzero_trace_isActive A B ht
  let X := pivotA A i g
  let Y := pivotB B i g
  let α : Fin 3→K := fun j=>A (i.succAbove j) g/A i g
  let β : Fin 3→K := fun j=>B g (i.succAbove j)/B g i
  obtain ⟨hDet,hTrace,hV⟩ := CharThree.traced_pivot_residual A B hMin.1 i g ha hb ht hT
  have H : CharThree.RankOneFrame X Y α β := by
    constructor
    · intro j k
      exact pivot_product_apply A B hMin.1 i g j k
    · exact hDet
    · exact hTrace
    · exact hV
  have hOrig (j : Fin 3) (hj : α j*β j≠0) :
      A (i.succAbove j) g*B g (i.succAbove j)≠0 := by
    obtain ⟨hja,hjb⟩ := mul_ne_zero_iff.mp hj
    have haj : A (i.succAbove j) g≠0 := by
      intro hz
      exact hja (by simp [α,hz])
    have hbj : B g (i.succAbove j)≠0 := by
      intro hz
      exact hjb (by simp [β,hz])
    exact mul_ne_zero haj hbj
  have hOne (j k : Fin 3) (hj : α j*β j≠0) (hk : α k*β k≠0) : j=k := by
    by_contra hn
    exact minimum_traced_three_impossible_charThree A B hMin g ht
      (Ne.symm (i.succAbove_ne j)) (Ne.symm (i.succAbove_ne k))
      (fun h=>hn (Fin.succAbove_right_injective h))
      (mul_ne_zero ha hb) (hOrig j hj) (hOrig k hk)
  have hS := CharThree.RankOneFrame.serial_of_atMostOne X Y α β H hOne (CharThree.two_ne (K:=K))
  exact (minimum_noFlag A B hMin) (serialFlag_lift_pivot A B i g ha hb hS)

/-- Every traced donor is singleton-active in characteristic three. -/
theorem minimum_nonzero_trace_singleton_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    ∃ i : Fin 4,A i g*B g i≠0 ∧ ∀ j,A j g*B g j≠0→j=i := by
  obtain ⟨i,ha,hb⟩ := nonzero_trace_isActive A B ht
  refine ⟨i,mul_ne_zero ha hb,?_⟩
  intro j hj
  by_contra hn
  exact minimum_traced_all_zeroT_impossible_charThree A B hMin g ht
    (minimum_multi_all_zeroT_charThree A B hMin g (Ne.symm hn) (mul_ne_zero ha hb) hj)

/-- Individual actual mixed nonzero pair existence, not a nonzero sum
of pairs (the sum equals zero in characteristic three). -/
theorem minimum_nonzero_trace_partner_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    ∃ h,h≠g ∧ pairTerm (B*A) g h≠0 := by
  by_contra hn
  apply minimum_traced_all_zeroT_impossible_charThree A B hMin g ht
  intro h
  by_cases he : h=g
  · subst h
    simp [pairTerm]
  · by_contra hne
    exact hn ⟨h,he,hne⟩

end
end SerialFour

#print axioms SerialFour.minimum_nonzero_trace_singleton_charThree
#print axioms SerialFour.minimum_nonzero_trace_partner_charThree
