import SerialFour.RankThreeTraceZero
import SerialFour.RankTwoNoCompatible
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)

/-- Exact crossing identities for a zero-trace donor after its active pivot. -/
theorem tracefree_pivot_cross_row (i : Fin 3) (g d : J)
    (ha : A i g≠0) (ht : donorTrace A B g=0) :
    (B*A) g d = B g (i.succAbove 0)*pivotA A i g 0 d+
      B g (i.succAbove 1)*pivotA A i g 1 d := by
  rw [donorTrace,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at ht
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two]
  unfold pivotA
  field_simp [ha]
  linear_combination A i d*ht

theorem tracefree_pivot_cross_col (i : Fin 3) (g d : J)
    (hb : B g i≠0) (ht : donorTrace A B g=0) :
    (B*A) d g = pivotB B i g d 0*A (i.succAbove 0) g+
      pivotB B i g d 1*A (i.succAbove 1) g := by
  rw [donorTrace,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at ht
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two]
  unfold pivotB
  field_simp [hb]
  linear_combination B d i*ht

theorem pivot_product_nonzero_three (hAB : A*B=1) (i : Fin 3) (g : J)
    (ha : A i g≠0) (hb : B g i≠0) :
    ∃ j k : Fin 2,(pivotA A i g*pivotB B i g) j k≠0 := by
  by_contra hn
  push_neg at hn
  have h00 := hn 0 0
  have h11 := hn 1 1
  have h01 := hn 0 1
  rw [pivot_product_apply A B hAB] at h00 h11 h01
  simp only [if_true] at h00 h11
  rw [if_neg (by decide : (0:Fin 2)≠1),zero_add] at h01
  have hA : A (i.succAbove 0) g≠0 := by
    intro h
    rw [h,zero_div,zero_mul,add_zero] at h00
    exact one_ne_zero h00
  have hB : B g (i.succAbove 1)≠0 := by
    intro h
    rw [h,zero_div,mul_zero,add_zero] at h11
    exact one_ne_zero h11
  exact mul_ne_zero (div_ne_zero hA ha) (div_ne_zero hB hb) h01

theorem tracefree_pivot_left_ann (hAB : A*B=1) (i : Fin 3) (g : J)
    (ha : A i g≠0) (hb : B g i≠0) (ht : donorTrace A B g=0) :
    ∀ j : Fin 2,
      B g (i.succAbove 0)*(pivotA A i g*pivotB B i g) 0 j+
      B g (i.succAbove 1)*(pivotA A i g*pivotB B i g) 1 j=0 := by
  rw [donorTrace,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at ht
  intro j
  fin_cases j
  · change B g (i.succAbove 0)*(pivotA A i g*pivotB B i g) 0 0+
      B g (i.succAbove 1)*(pivotA A i g*pivotB B i g) 1 0=0
    rw [pivot_product_apply A B hAB,pivot_product_apply A B hAB]
    simp only [if_true,if_neg (by decide : (1:Fin 2)≠0),zero_add]
    field_simp [ha,hb]
    linear_combination B g (i.succAbove 0)*ht
  · change B g (i.succAbove 0)*(pivotA A i g*pivotB B i g) 0 1+
      B g (i.succAbove 1)*(pivotA A i g*pivotB B i g) 1 1=0
    rw [pivot_product_apply A B hAB,pivot_product_apply A B hAB]
    simp only [if_true,if_neg (by decide : (0:Fin 2)≠1),zero_add]
    field_simp [ha,hb]
    linear_combination B g (i.succAbove 1)*ht

theorem tracefree_pivot_right_ann (hAB : A*B=1) (i : Fin 3) (g : J)
    (ha : A i g≠0) (hb : B g i≠0) (ht : donorTrace A B g=0) :
    ∀ j : Fin 2,
      (pivotA A i g*pivotB B i g) j 0*A (i.succAbove 0) g+
      (pivotA A i g*pivotB B i g) j 1*A (i.succAbove 1) g=0 := by
  rw [donorTrace,Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at ht
  intro j
  fin_cases j
  · change (pivotA A i g*pivotB B i g) 0 0*A (i.succAbove 0) g+
      (pivotA A i g*pivotB B i g) 0 1*A (i.succAbove 1) g=0
    rw [pivot_product_apply A B hAB,pivot_product_apply A B hAB]
    simp only [if_true,if_neg (by decide : (0:Fin 2)≠1),zero_add]
    field_simp [ha,hb]
    linear_combination A (i.succAbove 0) g*ht
  · change (pivotA A i g*pivotB B i g) 1 0*A (i.succAbove 0) g+
      (pivotA A i g*pivotB B i g) 1 1*A (i.succAbove 1) g=0
    rw [pivot_product_apply A B hAB,pivot_product_apply A B hAB]
    simp only [if_true,if_neg (by decide : (1:Fin 2)≠0),zero_add]
    field_simp [ha,hb]
    linear_combination A (i.succAbove 1) g*ht

end
end SerialFour
#print axioms SerialFour.tracefree_pivot_cross_row
#print axioms SerialFour.tracefree_pivot_left_ann
#print axioms SerialFour.tracefree_pivot_right_ann
