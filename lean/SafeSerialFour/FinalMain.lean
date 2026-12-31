import SafeSerialFour.SafeCharP
import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalDispatch
import SafeSerialFour.MinimumReduction
import SafeSerialFour.DoublePlaneFinish
import SafeSerialFour.SingletonMain
import SafeSerialFour.DoubleDoubleMain
import SafeSerialFour.DoubleSingleMain

open scoped Matrix

namespace SafeSerialFour
noncomputable section
variable {J K : Type} [Fintype J] [DecidableEq J] [Field K] [SafeCharFour K]

/-- Every minimum-size counterexample is impossible. This is the final
combination of the four verified rank-plane cases with the earlier
active-layer, O/N2, and radical-zero exclusions. -/
theorem minimum_failure_impossible
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : False := by
  apply FinalRanks.minimum_failure_final_dispatch A B hMin
  · intro C D hM hN hrC hrD
    exact FinalRanks.rank22_impossible C D hM hN
      (minimum_active_triple_zero C D hM) hrC hrD
  · intro C D hM Q hS
    exact FinalCert.singleton_plane_impossible C D hM Q hS.distinct
  · intro C D hM Q hS
    exact Q.no_double_double_rank3 hM (minimum_active_triple_zero C D hM)
      hS.z0 hS.z1 hS.z2 hS.z3
  · intro C D hM Q hS
    exact Q.no_double_single_rank3 hM (minimum_active_triple_zero C D hM)
      (Q.z 3) hS.z3_ne0 hS.z3_ne1 hS.z0 hS.z1 hS.z2 rfl

/-- Prescribed serial-four theorem in characteristic other than 2 or 3, in its stronger
rectangular paired-matrix identity form. No matroid or exchange
hypothesis beyond the actual identity product is assumed. -/
theorem rectangular_serial_four_safeChar : RectangularConjecture := by
  apply rectangular_of_no_minima
  intro Fld instFld instChar F hf
  letI := F.donorFinite
  letI := F.donorDecEq
  change MinimumFailure F.A F.B at hf
  exact minimum_failure_impossible F.A F.B hf

/-- Literal rectangular four-element chain under the characteristic-other-than-2-or-3
hypothesis, without assuming the conjecture as a premise. -/
theorem serial_four_safeChar (A : Matrix (Fin 4) J K)
    (B : Matrix J (Fin 4) K) (hAB : A*B=1) :
    Serial4 A B :=
  rectangular_serial_four_safeChar J K A B hAB

/-- Exact prescribed four-element serial chain between the two full
ambient bases represented by an invertible transition matrix. Every
prefix consists of the same ordered exchanges; no other labels move. -/
theorem actual_serial_four_safeChar
    (T : Matrix J J K) (hT : T.det≠0) (x : Fin 4↪J) :
    ActualSerial4 T x :=
  rectangular_to_actual rectangular_serial_four_safeChar T hT x
end

section
variable {J K : Type} [Fintype J] [DecidableEq J] [Field K]

/-- Literal paired-prefix result with only the two explicit scalar hypotheses. -/
theorem serial_four_ne_two_three (A : Matrix (Fin 4) J K)
    (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) : Serial4 A B := by
  letI : SafeCharFour K := ⟨h2,h3⟩
  exact serial_four_safeChar A B hAB

/-- Literal full ambient exchange result with the exact same prefixes. -/
theorem actual_serial_four_ne_two_three (T : Matrix J J K)
    (hT : T.det ≠ 0) (x : Fin 4 ↪ J)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) : ActualSerial4 T x := by
  letI : SafeCharFour K := ⟨h2,h3⟩
  exact actual_serial_four_safeChar T hT x

end
end SafeSerialFour
#print axioms SafeSerialFour.minimum_failure_impossible
#print axioms SafeSerialFour.rectangular_serial_four_safeChar
#print axioms SafeSerialFour.serial_four_safeChar
#print axioms SafeSerialFour.actual_serial_four_safeChar

namespace SafeSerialFour
section
variable {J K : Type} [Fintype J] [DecidableEq J] [Field K]

/-- Every field of prime characteristic at least five is covered. -/
theorem serial_four_charP_ge_five (p : ℕ) [CharP K p] (hp : 5 ≤ p)
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) : Serial4 A B := by
  letI : SafeCharFour K := SafeCharFour.ofCharP p hp
  exact serial_four_safeChar A B hAB

theorem actual_serial_four_charP_ge_five (p : ℕ) [CharP K p] (hp : 5 ≤ p)
    (T : Matrix J J K) (hT : T.det ≠ 0) (x : Fin 4 ↪ J) : ActualSerial4 T x := by
  letI : SafeCharFour K := SafeCharFour.ofCharP p hp
  exact actual_serial_four_safeChar T hT x

end
end SafeSerialFour
#print axioms SafeSerialFour.serial_four_charP_ge_five
#print axioms SafeSerialFour.actual_serial_four_charP_ge_five

#print axioms SafeSerialFour.serial_four_ne_two_three
#print axioms SafeSerialFour.actual_serial_four_ne_two_three
