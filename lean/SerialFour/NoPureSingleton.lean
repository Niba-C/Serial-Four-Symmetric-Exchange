import SerialFour.NoPure

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- A singleton-active donor of a failed rectangular rank-four identity
frame has neither a dense column nor a dense row. Uses only all-field
rank-three serial exchange, via the now field-free no-pure lemma. -/
theorem minimum_trace_singleton_no_dense
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (r : Fin 4)
    (hr : A r g*B g r≠0) (hOnly : ∀i,A i g*B g i≠0→i=r) :
    (∃i,A i g=0)∧(∃i,B g i=0) := by
  obtain ⟨⟨j,hjr,hAj⟩,⟨k,hkr,hBk⟩⟩ :=
    minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hr).1 (mul_ne_zero_iff.mp hr).2
  refine ⟨⟨k,?_⟩,⟨j,?_⟩⟩
  · by_contra hn
    exact hkr (hOnly k (mul_ne_zero hn hBk))
  · by_contra hn
    exact hjr (hOnly j (mul_ne_zero hAj hn))

end
end SerialFour
#print axioms SerialFour.minimum_trace_singleton_no_dense
