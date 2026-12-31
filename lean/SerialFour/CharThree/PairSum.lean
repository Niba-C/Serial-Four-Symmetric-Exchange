import SerialFour.ProjectionActual
import SerialFour.CharThreeScalar

open Matrix
open scoped BigOperators Matrix
namespace SerialFour
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- In characteristic three the exact full mixed-pair sum of every donor
vanishes, following from idempotence and trace four of the actual BA. -/
theorem pair_sum_charThree (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (g : J) : (∑ d : J,pairTerm (B*A) g d)=0 := by
  classical
  let P:=B*A
  have ht : (∑ d : J,P d d)=(4:K) := gram_trace A B hAB
  have he := congrArg (fun X : Matrix J J K=>X g g) (gram_idempotent A B hAB)
  change (∑ d : J,P g d*P d g)=P g g at he
  change (∑ d : J,(P g g*P d d-P g d*P d g))=0
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,ht,he,CharThree.four_eq_one,mul_one,sub_self]

#print axioms pair_sum_charThree
end SerialFour
