import SerialFour.CharThreeSource33KindSTraceConditional
import SerialFour.CharThreeSource23Actual

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem exists_typeS_traced (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a : J, TypeSTraced A B a :=
  exists_typeS_traced_of_inputs A B
    (Source23.minimum_traceInputs A B hMin) hMin h hSource hProp

#print axioms exists_typeS_traced
end SerialFour.Source33
