import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.PairStrong
import SerialFour.AtomClassification
import SerialFour.ActualNearTight
import SerialFour.GramConnected

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem serialFlag_iff_serial4 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) :
    SerialFlag A B ↔ Serial4 A B := Iff.rfl

theorem minimum_noFlag (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : ¬SerialFlag A B :=
  fun h => hMin.2.1 ((serialFlag_iff_serial4 A B).mp h)

theorem nonzero_trace_isActive (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {g : J} (ht : (B*A) g g ≠ 0) : IsActive A B g := by
  by_contra hn
  apply ht
  rw [Matrix.mul_apply]
  apply Fintype.sum_eq_zero
  intro i
  by_contra hh
  exact hn ⟨i,(mul_ne_zero_iff.mp hh).2,(mul_ne_zero_iff.mp hh).1⟩

theorem trace_pair_zero_of_noFlag [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (hNo : ¬SerialFlag A B) :
    ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0 :=
  fun g h hg hh => senior_pair_zero_of_noFlag A B hAB hNo
    (nonzero_trace_isActive A B hg) (nonzero_trace_isActive A B hh)

theorem minimum_trace_pair_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) :
    ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0 :=
  trace_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)

theorem minimum_zero_trace_active_all_pair_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g = 0)
    (ha : ∃ i, A i g * B g i ≠ 0) :
    ∀ h, pairTerm (B*A) g h = 0 :=
  zero_trace_active_all_pair_zero A B hMin
    (reachAtMostOneA_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)) g ht ha


end
end SerialFour

#print axioms SerialFour.minimum_zero_trace_active_all_pair_zero
