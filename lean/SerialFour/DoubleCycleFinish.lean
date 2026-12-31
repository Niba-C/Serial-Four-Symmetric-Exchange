import SerialFour.CharThreeScalar
import SerialFour.DoubleCycleResidual
open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem PureAtom.inactive {d : J} {a b : Fin 4} (D : PureAtom A B d a b) (hab : a≠b) :
    ¬IsActive A B d := by
  rintro ⟨i,ha,hb⟩
  by_cases hi : i=a
  · exact hb (D.B_zero i (hi.symm ▸ hab))
  · exact ha (D.A_zero i hi)

namespace CycleBlockData
variable {r s k l : Fin 4} {g h p q : J}
variable (C : CycleBlockData A B r s k l g h p q)
include C

theorem sum_F [CharP K 3] (hMin : MinimumFailure A B) : ∑ d:J,C.F d=0 := by
  have h1 : (∑ d:J,(A k d-A s d)*B d l)=0 := by
    calc
      _ = (A*B) k l-(A*B) s l := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hMin.1,Matrix.one_apply_ne C.hkl,Matrix.one_apply_ne C.hsl,sub_self]
  have h2 : (∑ d:J,(A l d-A r d)*B d k)=0 := by
    calc
      _ = (A*B) l k-(A*B) r k := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hMin.1,Matrix.one_apply_ne (Ne.symm C.hkl),Matrix.one_apply_ne C.hrk,sub_self]
  simp [F,Finset.sum_add_distrib,h1,h2]

theorem impossible [CharP K 3] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B) : False :=
  C.G.mandatory_partner_impossible C.H C.P hMin hTrace
    C.hrs C.hrk C.hrl C.hsk C.hsl C.hkl C.Bg C.Bh C.Bp

end CycleBlockData
end
end SerialFour

#print axioms SerialFour.CycleBlockData.impossible
