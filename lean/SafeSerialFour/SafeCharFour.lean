import ExactExchange.CommonMinor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SafeSerialFour

/-- Precisely the characteristic restriction used in the rank-four proof.
This class does not imply characteristic zero. -/
class SafeCharFour (K : Type*) [Field K] : Prop where
  two_ne_zero : (2 : K) ≠ 0
  three_ne_zero : (3 : K) ≠ 0

namespace SafeCharFour

variable {K : Type*} [Field K] [SafeCharFour K]

@[simp] theorem two_ne : (2 : K) ≠ 0 := SafeCharFour.two_ne_zero
@[simp] theorem three_ne : (3 : K) ≠ 0 := SafeCharFour.three_ne_zero

@[simp] theorem four_ne : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2*2 by ring]
  exact mul_ne_zero two_ne two_ne

@[simp] theorem six_ne : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2*3 by ring]
  exact mul_ne_zero two_ne three_ne

instance instNeZeroTwo : NeZero (2 : K) := ⟨two_ne⟩
instance instNeZeroThree : NeZero (3 : K) := ⟨three_ne⟩
instance instNeZeroFour : NeZero (4 : K) := ⟨four_ne⟩
instance instNeZeroSix : NeZero (6 : K) := ⟨six_ne⟩

theorem natCast_ne_zero_le_four {n : ℕ} (hn : n ≤ 4) (hp : 0 < n) :
    (n : K) ≠ 0 := by
  have he : n=1∨n=2∨n=3∨n=4 := by omega
  rcases he with h|h|h|h
  · subst n
    simpa using (one_ne_zero : (1 : K) ≠ 0)
  · subst n
    exact two_ne
  · subst n
    exact three_ne
  · subst n
    exact four_ne

/-- Injectivity only for the five naturals needed by rank-four projection.
No general natural/integer cast injectivity is assumed. -/
theorem natCast_inj_le_four {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    (a : K) = (b : K) ↔ a=b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hl|he|hg
    · exfalso
      exact natCast_ne_zero_le_four (K:=K) (n:=b-a) (by omega) (by omega)
        (by rw [Nat.cast_sub hl.le,h,sub_self])
    · exact he
    · exfalso
      exact natCast_ne_zero_le_four (K:=K) (n:=a-b) (by omega) (by omega)
        (by rw [Nat.cast_sub hg.le,h,sub_self])
  · intro h
    rw [h]

end SafeCharFour

/-- Integer units remain units under any ring homomorphism. In particular
the permutation sign is nonzero in every field, not just characteristic 0. -/
theorem intUnit_cast_ne_zero {K : Type*} [Field K] (u : ℤˣ) :
    (↑(↑u : ℤ) : K) ≠ 0 := by
  exact Units.ne_zero (Units.map (Int.castRingHom K).toMonoidHom u)

/-- Characteristic-zero fields are included, in this direction only. -/
instance (priority := 100) safeCharFour_of_charZero {K : Type*}
    [Field K] [CharZero K] : SafeCharFour K :=
  ⟨by norm_num,by norm_num⟩

#print axioms SafeCharFour.natCast_inj_le_four
#print axioms intUnit_cast_ne_zero
end SafeSerialFour
