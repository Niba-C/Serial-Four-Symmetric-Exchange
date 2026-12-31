import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import ExactExchange.CommonMinor

namespace SerialFour.CharThree

variable {K : Type*} [Field K] [CharP K 3]

@[simp] theorem three_zero : (3:K)=0 :=
  (CharP.cast_eq_zero_iff K 3 3).mpr (dvd_refl _)

@[simp] theorem two_ne : (2:K)≠0 := by
  intro h
  have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp h
  have hl := Nat.le_of_dvd (by decide : 0<2) hd
  omega

@[simp] theorem four_eq_one : (4:K)=1 := by
  have h := three_zero (K:=K)
  linear_combination h

@[simp] theorem four_ne : (4:K)≠0 := by
  rw [four_eq_one]
  exact one_ne_zero

instance instNeZeroTwo : NeZero (2:K) := ⟨two_ne⟩
instance instNeZeroFour : NeZero (4:K) := ⟨four_ne⟩

theorem two_ne_one : (2:K)≠1 := by
  intro h
  exact (one_ne_zero : (1:K)≠0) (by linear_combination h)

theorem cast_zero_rank_le_four {n : ℕ} (hn : n≤4) :
    (n:K)=0 ↔ n=0∨n=3 := by
  have he : n=0∨n=1∨n=2∨n=3∨n=4 := by omega
  rcases he with h|h|h|h|h <;> subst n
  · simp
  · simp
  · simp [two_ne]
  · simp [three_zero]
  · simp [four_ne]

theorem cast_four_rank_le_four {n : ℕ} (hn : n≤4) :
    (n:K)=4 ↔ n=1∨n=4 := by
  have he : n=0∨n=1∨n=2∨n=3∨n=4 := by omega
  rcases he with h|h|h|h|h <;> subst n
  · simp [four_eq_one]
  · simp [four_eq_one]
  · simp [four_eq_one,two_ne_one]
  · simp [four_eq_one,three_zero]
  · simp

end SerialFour.CharThree

#print axioms SerialFour.CharThree.cast_zero_rank_le_four
#print axioms SerialFour.CharThree.cast_four_rank_le_four
