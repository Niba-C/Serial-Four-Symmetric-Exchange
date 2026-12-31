import SerialFour.Source23Main

open Matrix
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- All four Source23 input fields reduce to the two genuine early
characteristic-three conclusions, singleton activity and partner existence.
The remaining sparsity is an immediate consequence of the minimum
pure-factor exclusion. -/
theorem traceInputs_of_singleton_mixed
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (hUnique : ∀ d, (B*A) d d ≠ 0 → ∀ i j, A i d * B d i ≠ 0 →
      A j d * B d j ≠ 0 → i = j)
    (hPartner : ∀ d, (B*A) d d ≠ 0 → ∃ e, pairTerm (B*A) d e ≠ 0) :
    TraceInputs A B := by
  have hTwo := minimum_traced_two_A A B hMin
  refine ⟨hUnique,hTwo,?_,hPartner⟩
  intro d ht
  by_contra hn
  push_neg at hn
  obtain ⟨i,j,hij,hi,hj⟩ := hTwo d ht
  exact hij (hUnique d ht i j (mul_ne_zero hi (hn i)) (mul_ne_zero hj (hn j)))

#print axioms traceInputs_of_singleton_mixed
end SerialFour.Source23
