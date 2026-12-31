import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.FinalPartner
open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
theorem center_column_cancellation [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g d : J} {i : Fin 4} (hAct : A i g*B g i≠0) (hT : pairTerm (B*A) g d≠0)
    (hCross : B d i≠0) : ∃ v : Fin 4,v≠i∧A i g*B d i+A v g*B d v=0 := by
  have hReach : ∃ a b,(framePair A B g d).Reach a b := by
    by_contra hn
    push_neg at hn
    have hT' : (framePair A B g d).gramDet≠0 := by rw [framePair_gram]; exact hT
    have hz := PairData.crossing_zero_of_active_of_noReach hn hT' (k:=i) (Or.inl hAct)
    exact mul_ne_zero (mul_ne_zero_iff.mp hAct).1 hCross hz.1
  obtain ⟨e,hS⟩ := senior_reachable_shape_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) hT hReach
  let C := (framePair A B g d).rowPerm e
  have hiAct : C.a (e.symm i)*C.b (e.symm i)≠0 := by simpa [C,PairData.rowPerm,framePair] using hAct
  have hiCross : C.d (e.symm i)≠0 := by simpa [C,PairData.rowPerm,framePair] using hCross
  change C.OrderedSupport∨C.swapLabels.OrderedSupport∨C.swapFactors.OrderedSupport∨C.swapFactors.swapLabels.OrderedSupport at hS
  have hall : ∀ x : Fin 4,x=0∨x=1∨x=2∨x=3 := by decide
  rcases hS with H|H|H|H
  · rcases H with ⟨a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,hm⟩
    have h0 : e.symm i=0 := by
      rcases hall (e.symm i) with he|he|he|he
      · exact he
      · exact False.elim (hiAct (by rw [he,a1,zero_mul]))
      · exact False.elim (hiAct (by rw [he,b2,mul_zero]))
      · exact False.elim (hiAct (by rw [he,b3,mul_zero]))
    have he0 : e 0=i := by rw [←h0,e.apply_symm_apply]
    have hc : C.c 1*C.b 1*(C.a 0*C.d 0+C.a 3*C.d 3)=0 := by
      unfold PairData.pairWeight PairData.minorA PairData.minorB at hm
      rw [a1,c0,c3,d1,b3] at hm
      linear_combination -hm
    have hz := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero c1 b1)
    refine ⟨e 3,?_ ,?_⟩
    · rw [←he0]; exact e.injective.ne (by decide)
    · change A i g*B d i+A (e 3) g*B d (e 3)=0
      rw [←he0]
      exact hz
  · rcases H with ⟨a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,hm⟩
    have he : ∀ x : Fin 4,C.a x*C.b x=0 := by
      intro x
      fin_cases x
      · change C.a 0*C.b 0=0; rw [show C.a 0=0 from c0,zero_mul]
      · change C.a 1*C.b 1=0; rw [show C.b 1=0 from d1,mul_zero]
      · change C.a 2*C.b 2=0; rw [show C.a 2=0 from c2,zero_mul]
      · change C.a 3*C.b 3=0; rw [show C.a 3=0 from c3,zero_mul]
    exact False.elim (hiAct (he _))
  · rcases H with ⟨a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,hm⟩
    rcases hall (e.symm i) with he|he|he|he
    · exact False.elim (hiCross (he.symm ▸ c0))
    · exact False.elim (hiAct (by rw [he,show C.b 1=0 from a1,mul_zero]))
    · exact False.elim (hiAct (by rw [he,show C.a 2=0 from b2,zero_mul]))
    · exact False.elim (hiAct (by rw [he,show C.a 3=0 from b3,zero_mul]))
  · rcases H with ⟨a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,hm⟩
    have he : ∀ x : Fin 4,C.a x*C.b x=0 := by
      intro x
      fin_cases x
      · change C.a 0*C.b 0=0; rw [show C.b 0=0 from c0,mul_zero]
      · change C.a 1*C.b 1=0; rw [show C.a 1=0 from d1,zero_mul]
      · change C.a 2*C.b 2=0; rw [show C.b 2=0 from c2,mul_zero]
      · change C.a 3*C.b 3=0; rw [show C.b 3=0 from c3,mul_zero]
    exact False.elim (hiAct (he _))

end
end SerialFour
#print axioms SerialFour.center_column_cancellation
