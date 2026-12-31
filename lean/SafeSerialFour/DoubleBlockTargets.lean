import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleBlockNoThree
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

namespace BlockDonor
variable {g : J} {i ip j jp : Fin 4}
variable (G : BlockDonor A B g i ip j jp)
include G

theorem swapOpp : BlockDonor A B g i ip jp j :=
  ⟨G.Ai,G.Aip,G.Ajp,G.Aj,G.Bi,G.Bip,by linear_combination G.Bsum⟩

/-- Every centered label in a double block has exactly one target
coordinate in the opposite block. The other two center witnesses
preclude a row of support three via the low-B cut. -/
theorem single_target [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    (hEq : ∀ n,IsActive A B n→ A i n=A ip n∧A j n=A jp n)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    {h h' : J} (H : BlockDonor A B h j jp i ip) (H' : BlockDonor A B h' jp j i ip) :
    B g j=0∨B g jp=0 := by
  by_contra hn
  push_neg at hn
  have hz1 := G.other_block_target H hMin hTrace hTriple hEq hii hij hij' hipj hipj' hjj hn.1 hn.2
  have hz2 := G.swapOpp.other_block_target H' hMin hTrace hTriple
    (fun n hn=>⟨(hEq n hn).1,(hEq n hn).2.symm⟩) hii hij' hij hipj' hipj (Ne.symm hjj) hn.2 hn.1
  exact H.same_target_impossible hMin hTrace H' hz1 hz2 hjj (Ne.symm hij) (Ne.symm hipj)
    (Ne.symm hij') (Ne.symm hipj') hii

/-- Actual block donor with a specified target uniquely determines its
atom up to nonzero scalar. -/
theorem atom_proportional [SafeCharFour K] (hMin : MinimumFailure A B)
    {h : J} (H : BlockDonor A B h i ip j jp)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hG : B g jp=0) (hH : B h jp=0) : h=g := by
  have hgj : B g j= -B g i := by linear_combination G.Bsum-hG
  have hhj : B h j= -B h i := by linear_combination H.Bsum-hH
  let c := A i h*B h i/(A i g*B g i)
  apply minimum_proportional_eq A B hMin c
  ext r s
  change A r h*B h s=c*(A r g*B g s)
  rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj r with hr|hr|hr|hr <;>
    rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj s with hs|hs|hs|hs <;>
    simp [hr,hs,G.Aip,G.Aj,G.Ajp,G.Bip,hgj,hG,H.Aip,H.Aj,H.Ajp,H.Bip,hhj,hH,c] <;>
    field_simp [G.Ai,G.Bi]

end BlockDonor
end
end SafeSerialFour

#print axioms SafeSerialFour.BlockDonor.single_target
#print axioms SafeSerialFour.BlockDonor.atom_proportional
