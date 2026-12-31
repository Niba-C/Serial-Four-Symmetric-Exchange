import SafeSerialFour.SafeCharFour
import SafeSerialFour.ActiveTripleFinal
import SafeSerialFour.SameCenterMain
import SafeSerialFour.ActiveFourMain
import SafeSerialFour.ActiveLiftSplit
import SafeSerialFour.LowBBase

open Matrix
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Unconditional active principal-three vanishing in an actual minimum
failure, after the verified single-omitted same-center theorem. -/
theorem minimum_active_triple_zero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) :
    AllActiveTripleZero A B := by
  have hSame : SameCenterResolution A B := by
    intro r s k l g h d q hrs hrk hrl hsk hsl hkl hTriple hFull hg hh hd hgo hho hdo htd
    exact minimum_same_center_retain_zero A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
      hg hh hd hgo hho hdo htd
  exact minimum_active_triple_zero_of_same A B hMin hSame

theorem minimum_active_four_zero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4↪J) (hAct : ∀i,IsActive A B (f i)) :
    ((B*A).submatrix f f).det=0 :=
  minimum_active_four_det_zero A B hMin (minimum_active_triple_zero A B hMin) f hAct

/-- All active labels have nonzero trace, with the full active-three
and active-four layers and source/sink exclusion discharged. -/
theorem minimum_no_O [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) :
    AllActiveTraced A B :=
  minimum_no_O_of_active_layers A B hMin (minimum_active_triple_zero A B hMin)
    (minimum_active_four_zero A B hMin)

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_active_triple_zero
#print axioms SafeSerialFour.minimum_active_four_zero
#print axioms SafeSerialFour.minimum_no_O
