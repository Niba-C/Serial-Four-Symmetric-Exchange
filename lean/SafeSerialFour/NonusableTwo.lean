import SafeSerialFour.AdjacentTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J]
variable (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)

/-- In a rank-two identity frame, a label that can never belong to a
paired full basis has zero Gram trace. This is exactly the determinant
form of the image-line equals kernel-line observation. -/
theorem nonusable2_trace_zero (hAB : A*B=1) (g : J)
    (hNo : ∀ d,¬Compatible2 A B g d) : (B*A) g g=0 := by
  have hp (d : J) : detA2 A g d * detB2 B g d=0 := by
    by_contra hn
    exact hNo d (mul_ne_zero_iff.mp hn)
  have hsum : (∑ d : J,detA2 A g d*detB2 B g d)=(B*A) g g := by
    simp only [detA2,detB2,Matrix.mul_apply,Fin.sum_univ_two]
    have he (i j : Fin 2) : ∑ d : J,A i d*B d j=(1:Matrix (Fin 2) (Fin 2) K) i j := by
      rw [←hAB]
      rfl
    calc
      _ = A 0 g*B g 0*(∑ d : J,A 1 d*B d 1) -
          A 0 g*B g 1*(∑ d : J,A 1 d*B d 0) -
          A 1 g*B g 0*(∑ d : J,A 0 d*B d 1) +
          A 1 g*B g 1*(∑ d : J,A 0 d*B d 0) := by
          simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro d _
          ring
      _ = _ := by rw [he 1 1,he 1 0,he 0 1,he 0 0]; simp [Matrix.one_apply]; ring
  rw [Finset.sum_eq_zero (fun d _=>hp d)] at hsum
  exact hsum.symm

theorem nonusable2_mutual_zero (hAB : A*B=1) {g h : J}
    (hgNo : ∀ d,¬Compatible2 A B g d) (hhNo : ∀ d,¬Compatible2 A B h d)
    (hgA : ∃ i,A i g≠0) (hhB : ∃ i,B h i≠0) :
    (B*A) g h=0 := by
  have hgT := nonusable2_trace_zero A B hAB g hgNo
  have hhT := nonusable2_trace_zero A B hAB h hhNo
  have he : A 0 g*A 1 h-A 1 g*A 0 h=0 ∨ B g 0*B h 1-B g 1*B h 0=0 := by
    by_contra hn
    push_neg at hn
    exact hgNo h ⟨by simpa [detA2,mul_comm] using hn.1,by simpa [detB2,mul_comm] using hn.2⟩
  rcases he with he|he
  · obtain ⟨i,hi⟩ := hgA
    apply mul_left_cancel₀ hi
    rw [mul_zero]
    rw [Matrix.mul_apply,Fin.sum_univ_two] at hgT ⊢
    fin_cases i
    · change A 0 g*(B g 0*A 0 h+B g 1*A 1 h)=0
      linear_combination A 0 h*hgT+B g 1*he
    · change A 1 g*(B g 0*A 0 h+B g 1*A 1 h)=0
      linear_combination A 1 h*hgT-B g 0*he
  · obtain ⟨i,hi⟩ := hhB
    apply mul_left_cancel₀ hi
    rw [mul_zero]
    rw [Matrix.mul_apply,Fin.sum_univ_two] at hhT ⊢
    fin_cases i
    · change B h 0*(B g 0*A 0 h+B g 1*A 1 h)=0
      linear_combination B g 0*hhT-A 1 h*he
    · change B h 1*(B g 0*A 0 h+B g 1*A 1 h)=0
      linear_combination B g 1*hhT+A 0 h*he

#print axioms nonusable2_trace_zero
#print axioms nonusable2_mutual_zero
end SafeSerialFour
