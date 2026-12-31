import SerialFour.NoPureSingleton
import SerialFour.CharThreeTracedMain

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- The endpoint proved by the new characteristic-three singleton theorem
replaces the old nonzero-3 opposite-partner argument. -/
theorem minimum_nonzero_trace_no_dense_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃i,A i g=0)∧(∃i,B g i=0) := by
  obtain ⟨r,hr,hOnly⟩ := minimum_nonzero_trace_singleton_charThree A B hMin g ht
  exact minimum_trace_singleton_no_dense A B hMin g r hr hOnly

/-- Compatibility wrapper for old geometric branches premised on an N2
donor. The actual hypothesis is impossible in characteristic three. This
is not an assertion that such a donor exists or that 3 is nonzero. -/
theorem minimum_nonzero_trace_multiply_active_shape_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    {r s : Fin 4} (hrs : r≠s)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0) :
    ∃ h : J, h≠g ∧ OppositePartner A B g h r s ∧
      pairTerm (B*A) g h=3*(B*A) g g ∧
      (∀d≠h,pairTerm (B*A) g d=0) ∧
      (∀i : Fin 4,A i g*B g i≠0→i=r∨i=s) := by
  obtain ⟨i,_,hi⟩ := minimum_nonzero_trace_singleton_charThree A B hMin g ht
  exact False.elim (hrs ((hi r hr).trans (hi s hs).symm))

/-- Literal old activity-disjunction interface, with the N1 branch
actually established by the new characteristic-three proof. -/
theorem minimum_nonzero_trace_activity_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃r,A r g*B g r≠0 ∧ ∀i,A i g*B g i≠0→i=r) ∨
    (∃ r s h,r≠s ∧ A r g*B g r≠0 ∧ A s g*B g s≠0 ∧ h≠g ∧
      OppositePartner A B g h r s ∧ pairTerm (B*A) g h=3*(B*A) g g ∧
      (∀ d≠h,pairTerm (B*A) g d=0) ∧
      (∀i,A i g*B g i≠0→i=r∨i=s)) :=
  Or.inl (minimum_nonzero_trace_singleton_charThree A B hMin g ht)

end
end SerialFour

#print axioms SerialFour.minimum_nonzero_trace_no_dense_charThree
#print axioms SerialFour.minimum_nonzero_trace_multiply_active_shape_charThree
#print axioms SerialFour.minimum_nonzero_trace_activity_charThree
