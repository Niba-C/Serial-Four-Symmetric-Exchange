import SafeSerialFour.SafeCharFour
import Mathlib.Algebra.CharP.Basic

namespace SafeSerialFour.SafeCharFour
variable {K : Type*} [Field K]

theorem ofCharP (p : ℕ) [CharP K p] (hp : 5 ≤ p) :
    SafeCharFour K := by
  constructor
  · intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · intro h
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff K p 3).mp h
    have hl := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega

end SafeSerialFour.SafeCharFour

#print axioms SafeSerialFour.SafeCharFour.ofCharP
