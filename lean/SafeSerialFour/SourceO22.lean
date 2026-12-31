import SafeSerialFour.AtomClassification

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Sum on four coordinates with only two possible nonzero terms. -/
theorem sum_on_two (f : Fin 4 → K) (r s : Fin 4) (hrs : r ≠ s)
    (hZero : ∀ i, i ≠ r → i ≠ s → f i = 0) :
    ∑ i, f i = f r + f s := by
  classical
  have he : (∑ i ∈ ({r,s} : Finset (Fin 4)), f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    exact hZero i hi.1 hi.2
  rw [← he]
  simp [hrs]

/-- In an identity frame, a trace-zero active atom with both supports
exactly its two active coordinates cannot be a source among all active
atoms. The two-support hypothesis is essential: this argument does not
extend to an A2/B3 source (the historical omitted case). -/
theorem O22_not_source (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) (g : J) (r s : Fin 4) (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hA : ∀ i, i ≠ r → i ≠ s → A i g = 0)
    (hB : ∀ i, i ≠ r → i ≠ s → B g i = 0)
    (htrace : (B*A) g g = 0)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False := by
  have hArec : A * (B*A) = A := by rw [← Matrix.mul_assoc,hAB,Matrix.one_mul]
  have he := congrArg (fun M : Matrix (Fin 4) J K => M r g) hArec
  rw [Matrix.mul_apply] at he
  have hn : ∀ d : J, A r d * (B*A) d g = 0 := by
    intro d
    by_cases hIn : (B*A) d g = 0
    · simp [hIn]
    · have hInactive : ∀ i : Fin 4, A i d * B d i = 0 := by
        intro i
        by_contra ha
        exact hIn (hSource d ⟨i,ha⟩)
      have hOut : (B*A) g d = 0 := by
        have hh := hPair d
        unfold pairTerm at hh
        rw [htrace,zero_mul,zero_sub,neg_eq_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_right hIn
      have hEqOut : B g r * A r d + B g s * A s d = 0 := by
        rw [Matrix.mul_apply,sum_on_two _ r s hrs] at hOut
        · exact hOut
        · intro i hi hj
          simp [hB i hi hj]
      have hAr : A r d = 0 := by
        by_contra har
        have has : A s d ≠ 0 := by
          intro hz
          rw [hz,mul_zero,add_zero] at hEqOut
          exact mul_ne_zero (mul_ne_zero_iff.mp hr).2 har hEqOut
        have hBr : B d r = 0 := (mul_eq_zero.mp (hInactive r)).resolve_left har
        have hBs : B d s = 0 := (mul_eq_zero.mp (hInactive s)).resolve_left has
        have hEqIn : (B*A) d g = B d r * A r g + B d s * A s g := by
          rw [Matrix.mul_apply]
          apply sum_on_two _ r s hrs
          intro i hi hj
          simp [hA i hi hj]
        exact hIn (by rw [hEqIn,hBr,hBs]; simp)
      rw [hAr,zero_mul]
  rw [Finset.sum_eq_zero (fun d _ => hn d)] at he
  exact (mul_ne_zero_iff.mp hr).1 he.symm

#print axioms sum_on_two
#print axioms O22_not_source

end SafeSerialFour
