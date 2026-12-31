import SerialFour.SafeCharFour
import SerialFour.SingletonChart

open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def cycleB (i : Fin 4) : AtomRep K :=
  Btype f1230 i (f1230 (f1230 i)) (f1230 (f1230 (f1230 i))) 1

theorem cycle_rotate :
    ∀ i : Fin 4,∃ p : Equiv.Perm (Fin 4),p 0=i ∧ ∀ r,p (f1230 r)=f1230 (p r) := by
  decide

theorem cycle_relabel_eq (p : Equiv.Perm (Fin 4)) (hp : ∀r,p (f1230 r)=f1230 (p r)) :
    relabelF f1230 p=f1230 := by
  funext r
  apply p.injective
  simp [relabelF,hp]

end
end SerialFour.FinalCert
