import SerialFour.CharThree.FinalMain
import SerialFour.MinimumReduction

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- The completed characteristic-three proof, passed through the original
field-independent minimum-donor reduction. The input is the actual
rectangular identity product, with no additional matroid hypotheses. -/
theorem serial_four_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1) :
    Serial4 A B := by
  classical
  by_contra hn
  let F : FailureFrame K := ⟨J,inferInstance,inferInstance,A,B,hAB,hn⟩
  obtain ⟨G,hG⟩ := F.exists_minimum
  letI := G.donorFinite
  letI := G.donorDecEq
  change MinimumFailure G.A G.B at hG
  exact minimum_failure_impossible_charThree G.A G.B hG

/-- The complete arbitrary-ambient-rank prescribed-four theorem in a
field of characteristic three, for the actual full replacement matrices. -/
theorem actual_serial_four_charThree
    (T : Matrix J J K) (hT : T.det≠0) (x : Fin 4↪J) :
    ActualSerial4 T x :=
  (actualSerial4_iff T hT x).mpr
    (serial_four_charThree (transitionA T x) (transitionB T x) (transition_identity T hT x))

/-- Explicit characteristic-three paired-prefix statement, avoiding
any ambiguity in the two orderings and the prefix interpretation. -/
theorem literal_rectangular_four_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1) :
    ∃ (r : Equiv.Perm (Fin 4)) (d : Fin 4↪J),∀ (k : ℕ) (hk : k≤4),
      (A.submatrix
        (fun i : Fin k=>r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)).det≠0∧
      (B.submatrix
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
        (fun i : Fin k=>r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)).det≠0 := by
  obtain ⟨r,d,h⟩ := serial_four_charThree A B hAB
  exact ⟨r,d,fun k hk=>h k hk⟩

end
end SerialFour
#print axioms SerialFour.serial_four_charThree
#print axioms SerialFour.actual_serial_four_charThree
#print axioms SerialFour.literal_rectangular_four_charThree
