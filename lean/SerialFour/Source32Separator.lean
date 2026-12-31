import SerialFour.Source32Coordinates

open Matrix
open scoped BigOperators Matrix

namespace SerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- In the one-sided traced source case, a reconstructing R atom whose
fourth row coefficient is nonzero forces a rank-one separator.  No
characteristic or nonzero-trace counting assumption is used here. -/
theorem no_neutral_trace_separator {g q : J} {γ : K}
    (h : Shape A B g γ) (hAB : A * B = 1)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hProp : SourceProperties A B)
    (hNoNeutralTrace : ∀ d, IsNeutral A B d → (B*A) d d = 0)
    (hSparse : ∀ d, (B*A) d d = 0 → (∃ i, A i d * B d i ≠ 0) →
       ∃ i, A i d = 0)
    (hOPair : ∀ d, (B*A) d d = 0 → (∃ i, A i d * B d i ≠ 0) →
       pairTerm (B*A) d q = 0)
    (hq : Reconstruct A B q) (hq3 : B q 3 ≠ 0) : False := by
  classical
  have hqA3 := hProp.reconstruct_missing q hq
  have hterm (d : J) : A 0 d * (B d 0 + B d 1) = 0 := by
    by_cases hy : y A d = 0
    · by_contra hn
      have ha0 := (mul_ne_zero_iff.mp hn).1
      have hb01 := (mul_ne_zero_iff.mp hn).2
      have ha1eq : A 1 d = A 0 d := (sub_eq_zero.mp hy).symm
      have ha1 : A 1 d ≠ 0 := by rwa [ha1eq]
      have hAct : ∃ i, A i d * B d i ≠ 0 := by
        by_cases hb0 : B d 0 = 0
        · have hb1 : B d 1 ≠ 0 := by
            intro hz
            exact hb01 (by simp [hb0,hz])
          exact ⟨1,mul_ne_zero ha1 hb1⟩
        · exact ⟨0,mul_ne_zero ha0 hb0⟩
      have hX : X B d = 0 := (backward_cross A B h d).symm.trans (hSource d hAct)
      have ht := hNoNeutralTrace d ⟨hy,hX⟩
      have hDq : (B*A) d q ≠ 0 := by
        rw [Matrix.mul_apply,Fin.sum_univ_four,hq.a1,hq.a2,hqA3]
        simp only [mul_zero,add_zero]
        rw [← add_mul]
        exact mul_ne_zero hb01 hq.a0
      have hqp := hOPair d ht hAct
      unfold pairTerm at hqp
      rw [ht,zero_mul,zero_sub,neg_eq_zero] at hqp
      have hqd : (B*A) q d = 0 := (mul_eq_zero.mp hqp).resolve_left hDq
      have he : B q 2 * A 2 d + B q 3 * A 3 d = 0 := by
        simpa [Matrix.mul_apply,Fin.sum_univ_four,hq.b0,hq.b1] using hqd
      obtain ⟨i,hi⟩ := hSparse d ht hAct
      have hz : A 2 d = 0 ∨ A 3 d = 0 := by
        fin_cases i
        · exact (ha0 hi).elim
        · exact (ha1 hi).elim
        · exact Or.inl hi
        · exact Or.inr hi
      have ⟨ha2,ha3⟩ : A 2 d = 0 ∧ A 3 d = 0 := by
        rcases hz with hz | hz
        · refine ⟨hz, ?_⟩
          rw [hz,mul_zero,zero_add] at he
          exact (mul_eq_zero.mp he).resolve_left hq3
        · refine ⟨?_,hz⟩
          rw [hz,mul_zero,add_zero] at he
          exact (mul_eq_zero.mp he).resolve_left hq.b2
      apply hn
      rw [Matrix.mul_apply,Fin.sum_univ_four,ha1eq,ha2,ha3] at ht
      simp only [mul_zero,add_zero] at ht
      calc
        A 0 d * (B d 0 + B d 1) = B d 0 * A 0 d + B d 1 * A 0 d := by ring
        _ = 0 := ht
    · have hX := (L_R_disjoint A B h hPair d).resolve_left hy
      have hb2 := hProp.L_B2_zero d hy
      unfold X at hX
      rw [hb2,add_zero] at hX
      rw [hX,mul_zero]
  have hs : (∑ d : J, A 0 d * (B d 0 + B d 1)) = 0 :=
    Finset.sum_eq_zero (fun d _ => hterm d)
  have he : (∑ d : J, A 0 d * (B d 0 + B d 1)) =
      (A*B) 0 0 + (A*B) 0 1 := by
    simp [Matrix.mul_apply,mul_add,Finset.sum_add_distrib]
  rw [he,hAB] at hs
  simpa [Matrix.one_apply] using hs

/-- The needed nonzero fourth coefficient follows from any particular
trace-zero active atom on rows 2,3 with nonzero mixed product to q. -/
theorem reconstruct_B3_ne {q d : J} (hProp : SourceProperties A B)
    (hq : Reconstruct A B q) (hd2 : A 2 d ≠ 0)
    (hdq : (B*A) d q ≠ 0) (ht : (B*A) d d = 0)
    (hp : pairTerm (B*A) d q = 0) : B q 3 ≠ 0 := by
  intro hz
  unfold pairTerm at hp
  rw [ht,zero_mul,zero_sub,neg_eq_zero] at hp
  have he := (mul_eq_zero.mp hp).resolve_left hdq
  rw [Matrix.mul_apply,Fin.sum_univ_four,hq.b0,hq.b1,hz] at he
  simp only [zero_mul,zero_add,add_zero] at he
  exact (mul_ne_zero hq.b2 hd2) he

#print axioms no_neutral_trace_separator
#print axioms reconstruct_B3_ne
end SerialFour.Source32
