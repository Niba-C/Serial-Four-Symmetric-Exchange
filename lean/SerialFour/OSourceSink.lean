import SerialFour.CharThreeSource23Actual
import SerialFour.CharThreeScalar
import SerialFour.CharThreeTranspose
import SerialFour.SafeCharFour
import SerialFour.Source23Main
import SerialFour.SourceO22

open Matrix
namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Actual minimum-failure O22 source exclusion using the verified
global active trace-zero Gram condition, with no added pair assumption. -/
theorem minimum_O22_not_source [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (r s : Fin 4) (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hA : ∀ i, i ≠ r → i ≠ s → A i g = 0)
    (hB : ∀ i, i ≠ r → i ≠ s → B g i = 0)
    (ht : (B*A) g g = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False :=
  O22_not_source A B hMin.1 g r s hrs hr hs hA hB ht
    (minimum_zero_trace_active_all_pair_zero A B hMin g ht ⟨r,hr⟩) hSource

theorem minimum_O22_not_sink [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (r s : Fin 4) (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hA : ∀ i, i ≠ r → i ≠ s → A i g = 0)
    (hB : ∀ i, i ≠ r → i ≠ s → B g i = 0)
    (ht : (B*A) g g = 0)
    (hSink : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) g d = 0) : False := by
  apply minimum_O22_not_source B.transpose A.transpose (minimum_transpose A B hMin) g r s hrs
  · simpa [mul_comm] using hr
  · simpa [mul_comm] using hs
  · exact hB
  · exact hA
  · rw [← Matrix.transpose_mul]
    exact ht
  · intro d hd
    rw [← Matrix.transpose_mul]
    exact hSink d (by simpa [mul_comm] using hd)

/-- Actual transpose completion of the repaired source A2/B3 orientation:
an O atom with A3/B2 cannot be a sink. This is distinct from excluding
an A3/B2 SOURCE, which is handled by a different argument. -/
theorem minimum_O32_not_sink [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (g : J) (r s k l : Fin 4)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hrA : A r g ≠ 0) (hsA : A s g ≠ 0) (hkA : A k g ≠ 0) (hlA : A l g = 0)
    (hrB : B g r ≠ 0) (hsB : B g s ≠ 0) (hkB : B g k = 0) (hlB : B g l = 0)
    (hTrace : (B*A) g g = 0)
    (hSink : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) g d = 0) : False := by
  apply Source23.minimum_O23_not_source B.transpose A.transpose
    (minimum_transpose A B hMin) g r s k l hrs hrk hrl hsk hsl hkl
    hrB hsB hkB hlB hrA hsA hkA hlA
  · rw [← Matrix.transpose_mul]
    exact hTrace
  · intro d hd
    rw [← Matrix.transpose_mul]
    exact hSink d (by simpa [mul_comm] using hd)

#print axioms minimum_O22_not_source
#print axioms minimum_O22_not_sink
#print axioms minimum_O32_not_sink

end SerialFour
