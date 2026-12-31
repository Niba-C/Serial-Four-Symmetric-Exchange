import SerialFour.CharThreeScalar
import SerialFour.ActiveTripleFinal
import SerialFour.SameCenterMain
import SerialFour.CharThree.ActiveFourBridge
import SerialFour.ActiveLiftSplit
import SerialFour.OSourceComplete

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Unconditional active principal-three vanishing in an actual minimum
failure, after the verified single-omitted same-center theorem. -/
theorem minimum_active_triple_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) :
    ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0 := by
  have hSame : SameCenterResolution A B := by
    intro r s k l g h d q hrs hrk hrl hsk hsl hkl hTriple hFull hg hh hd hgo hho hdo htd
    exact minimum_same_center_retain_zero A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
      hg hh hd hgo hho hdo htd
  exact minimum_active_triple_zero_of_same A B hMin hSame

theorem minimum_active_four_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4↪J) (hAct : ∀i,IsActive A B (f i)) :
    ((B*A).submatrix f f).det=0 :=
  minimum_active_four_det_zero A B hMin (minimum_active_triple_zero A B hMin) f hAct

/-- All active labels have nonzero trace, with the full active-three
and active-four layers and source/sink exclusion discharged. -/
theorem minimum_no_O [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) :
    ∀ g,IsActive A B g→(B*A) g g≠0 :=
  minimum_no_O_of_active_layers A B hMin (minimum_O_not_sink A B hMin)
    (minimum_O_not_source A B hMin) (minimum_active_triple_zero A B hMin)
    (minimum_active_four_zero A B hMin)

end
end SerialFour

#print axioms SerialFour.minimum_active_triple_zero
#print axioms SerialFour.minimum_active_four_zero
#print axioms SerialFour.minimum_no_O
