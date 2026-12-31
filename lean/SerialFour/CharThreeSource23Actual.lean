import SerialFour.CharThreeSource23Inputs
import SerialFour.CharThreeTracedMain

open Matrix
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem minimum_traceInputs (hMin : MinimumFailure A B) : TraceInputs A B := by
  apply traceInputs_of_singleton_mixed A B hMin
  · intro d ht i j hi hj
    obtain ⟨r,_,hr⟩ := minimum_nonzero_trace_singleton_charThree A B hMin d ht
    exact (hr i hi).trans (hr j hj).symm
  · intro d ht
    obtain ⟨e,_,he⟩ := minimum_nonzero_trace_partner_charThree A B hMin d ht
    exact ⟨e,he⟩

theorem minimum_O23_not_source (hMin : MinimumFailure A B)
    (g : J) (r s k l : Fin 4)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hrA : A r g ≠ 0) (hsA : A s g ≠ 0) (hkA : A k g = 0) (hlA : A l g = 0)
    (hrB : B g r ≠ 0) (hsB : B g s ≠ 0) (hkB : B g k ≠ 0) (hlB : B g l = 0)
    (hTrace : (B*A) g g = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False :=
  minimum_O23_not_source_of_inputs A B hMin (minimum_traceInputs A B hMin)
    g r s k l hrs hrk hrl hsk hsl hkl hrA hsA hkA hlA hrB hsB hkB hlB hTrace hSource

#print axioms minimum_O23_not_source
end SerialFour.Source23
