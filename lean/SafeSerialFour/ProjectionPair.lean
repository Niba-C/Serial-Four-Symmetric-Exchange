import SafeSerialFour.SafeCharFour
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The two-label principal minor formula, also defined on repeated labels,
where it is zero. -/
def pairTerm (P : Matrix J J K) (g h : J) : K :=
  P g g * P h h - P g h * P h g

@[simp] theorem pairTerm_self (P : Matrix J J K) (g : J) :
    pairTerm P g g = 0 := by simp [pairTerm]

/-- Projection identity, without any nonzero-trace assumption on the fixed
label. This is the algebraic identity underlying the nonzero T-partner step. -/
theorem pairTerm_sum (P : Matrix J J K) (hP : P * P = P)
    (htr : P.trace = (4 : K)) (g : J) :
    ∑ h : J, pairTerm P g h = 3 * P g g := by
  have hm : ∑ h : J, P g h * P h g = P g g := by
    simpa only [Matrix.mul_apply] using
      congrArg (fun M : Matrix J J K => M g g) hP
  have ht : ∑ h : J, P h h = (4 : K) := htr
  simp only [pairTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hm]
  ring

theorem gram_idempotent (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) : (B * A) * (B * A) = B * A := by
  calc
    (B * A) * (B * A) = B * (A * B) * A := by simp only [Matrix.mul_assoc]
    _ = B * A := by rw [hAB, Matrix.mul_one]

theorem gram_trace (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) : (B * A).trace = (4 : K) := by
  rw [Matrix.trace_mul_comm, hAB, Matrix.trace_one]
  simp

theorem gram_pairTerm_sum (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) (g : J) :
    ∑ h : J, pairTerm (B * A) g h = 3 * (B * A) g g :=
  pairTerm_sum (B * A) (gram_idempotent A B hAB) (gram_trace A B hAB) g

/-- A trace-nonzero label necessarily has a distinct nonzero pair partner,
not just an abstract sum of coefficients. -/
theorem exists_nonzero_pairTerm [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A * B = 1) (g : J) (hg : (B * A) g g ≠ 0) :
    ∃ h : J, h ≠ g ∧ pairTerm (B * A) g h ≠ 0 := by
  by_contra hn
  have hzero : ∀ h : J, pairTerm (B * A) g h = 0 := by
    intro h
    by_cases he : h = g
    · subst h
      simp
    · by_contra hh
      exact hn ⟨h,he,hh⟩
  have hs := gram_pairTerm_sum A B hAB g
  simp only [hzero, Finset.sum_const_zero] at hs
  exact (mul_ne_zero (SafeCharFour.three_ne (K:=K)) hg) hs.symm

#print axioms pairTerm_sum
#print axioms gram_idempotent
#print axioms gram_trace
#print axioms gram_pairTerm_sum
#print axioms exists_nonzero_pairTerm

end SafeSerialFour
