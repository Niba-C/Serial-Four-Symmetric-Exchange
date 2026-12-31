import SerialFour.SafeCharFour
import SerialFour.SchurLift
import SerialFour.ActualClassification

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem no_pure_active_of_noFlag (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) {i : Fin 4} {g : J}
    (ha : A i g≠0) (hb : B g i≠0) :
    (∃ j≠i,A j g≠0) ∧ (∃ j≠i,B g j≠0) := by
  constructor
  · by_contra hn
    push_neg at hn
    exact hNo (serial4_of_pure_active A B hAB i g ha hb (Or.inl hn))
  · by_contra hn
    push_neg at hn
    exact hNo (serial4_of_pure_active A B hAB i g ha hb (Or.inr hn))

theorem minimum_no_pure_active (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {i : Fin 4} {g : J}
    (ha : A i g≠0) (hb : B g i≠0) :
    (∃ j≠i,A j g≠0) ∧ (∃ j≠i,B g j≠0) :=
  no_pure_active_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) ha hb

end
end SerialFour

#print axioms SerialFour.no_pure_active_of_noFlag
#print axioms SerialFour.minimum_no_pure_active
