import SerialFour.RankThreeResidualAlgebra

open Matrix
open scoped BigOperators

namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)

private theorem tracefree_column_line_contra
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0)
    (i : Fin 3) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (hPair : ∀d e,IsBilateral (pivotA A i g) (pivotB B i g) d→
      IsBilateral (pivotA A i g) (pivotB B i g) e→
      detA2 (pivotA A i g) d e=0) : False := by
  classical
  have hC := pivot_product_nonzero_three A B hAB i g ha hb
  have hL := tracefree_pivot_left_ann A B hAB i g ha hb (hTrace g)
  have hAnn := pairwise_columns_annihilated (pivotA A i g) (pivotB B i g)
    (fun j=>B g (i.succAbove j)) hPair hC hL
  have hPoint (d : J) (j : Fin 3) : (B*A) g d * B d j=0 := by
    by_cases hA : ∃ k,pivotA A i g k d≠0
    · by_cases hB : ∃ k,pivotB B i g d k≠0
      · rw [tracefree_pivot_cross_row A B i g d ha (hTrace g),
          hAnn d ⟨hA,hB⟩,zero_mul]
      · have hp : ∃ c : K,∀ j,B d j=c*B g j := by
          by_contra hn
          exact hB (pivotB_nonzero_of_not_proportional B i g d hb hn)
        obtain ⟨c,hc⟩ := hp
        by_cases hz : c=0
        · rw [hc j,hz,zero_mul,mul_zero]
        · have ht : donorTrace A B d=c*(B*A) g d := by
            rw [donorTrace,Matrix.mul_apply,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hc k]
            ring
          have he : c*(B*A) g d=0 := ht.symm.trans (hTrace d)
          rw [(mul_eq_zero.mp he).resolve_left hz,zero_mul]
    · push_neg at hA
      rw [tracefree_pivot_cross_row A B i g d ha (hTrace g)]
      simp [hA]
  have he : (B*A)*B=B := by rw [Matrix.mul_assoc,hAB,Matrix.mul_one]
  have hh := congrArg (fun M : Matrix J (Fin 3) K=>M g i) he
  change (∑ d : J,(B*A) g d*B d i)=B g i at hh
  rw [Fintype.sum_eq_zero _ (fun d=>hPoint d i)] at hh
  exact hb hh.symm

private theorem tracefree_row_line_contra
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0)
    (i : Fin 3) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (hPair : ∀d e,IsBilateral (pivotA A i g) (pivotB B i g) d→
      IsBilateral (pivotA A i g) (pivotB B i g) e→
      detB2 (pivotB B i g) d e=0) : False := by
  classical
  have hC := pivot_product_nonzero_three A B hAB i g ha hb
  have hL := tracefree_pivot_right_ann A B hAB i g ha hb (hTrace g)
  have hAnn := pairwise_rows_annihilated (pivotA A i g) (pivotB B i g)
    (fun j=>A (i.succAbove j) g) hPair hC hL
  have hPoint (d : J) (j : Fin 3) : A j d*(B*A) d g=0 := by
    by_cases hB : ∃ k,pivotB B i g d k≠0
    · by_cases hA : ∃ k,pivotA A i g k d≠0
      · rw [tracefree_pivot_cross_col A B i g d hb (hTrace g),
          hAnn d ⟨hA,hB⟩,mul_zero]
      · have hp : ∃ c : K,∀ j,A j d=c*A j g := by
          by_contra hn
          exact hA (pivotA_nonzero_of_not_proportional A i g d ha hn)
        obtain ⟨c,hc⟩ := hp
        by_cases hz : c=0
        · rw [hc j,hz,zero_mul,zero_mul]
        · have ht : donorTrace A B d=c*(B*A) d g := by
            rw [donorTrace,Matrix.mul_apply,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hc k]
            ring
          have he : c*(B*A) d g=0 := ht.symm.trans (hTrace d)
          rw [(mul_eq_zero.mp he).resolve_left hz,mul_zero]
    · push_neg at hB
      rw [tracefree_pivot_cross_col A B i g d hb (hTrace g)]
      simp [hB]
  have he : A*(B*A)=A := by rw [←Matrix.mul_assoc,hAB,Matrix.one_mul]
  have hh := congrArg (fun M : Matrix (Fin 3) J K=>M i g) he
  change (∑ d : J,A i d*(B*A) d g)=A i g at hh
  rw [Fintype.sum_eq_zero _ (fun d=>hPoint d i)] at hh
  exact ha hh.symm

/-- In a trace-zero rank-three identity frame, every active pivot has
some actual compatible residual donor pair, without using the aggregate
trace multiplier. Zero-factor labels need not be removed. -/
theorem tracefree_pivot_compatible
    (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0)
    (i : Fin 3) (g : J) (ha : A i g≠0) (hb : B g i≠0) :
    ∃ d e,Compatible2 (pivotA A i g) (pivotB B i g) d e := by
  by_contra hn
  push_neg at hn
  rcases noCompatible2_pairwise (pivotA A i g) (pivotB B i g) hn with hCol|hRow
  · exact tracefree_column_line_contra A B hAB hTrace i g ha hb hCol
  · exact tracefree_row_line_contra A B hAB hTrace i g ha hb hRow

end
end SerialFour
#print axioms SerialFour.tracefree_pivot_compatible
