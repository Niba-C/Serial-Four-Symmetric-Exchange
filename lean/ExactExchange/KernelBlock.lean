import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.Basic

namespace MatroidGap

variable {R K : Type*} [Fintype R] [DecidableEq R] [Field K]

/-- An ordinary determinant certificate for a square matrix with identity
outside columns and a triangular affected block. The two affected orderings
may differ, but must have the same range. No determinant sign accounting is
needed: eliminate a vector in the kernel in increasing key order. -/
theorem det_ne_zero_of_ordered_path {n : ℕ}
    (row col : Fin n ↪ R) (key : Fin n → ℕ)
    (hkey : Function.Injective key)
    (hrange : Set.range row = Set.range col)
    (M : Matrix R R K)
    (houtside : ∀ i j, j ∉ Set.range col → M i j = if i = j then 1 else 0)
    (hdiag : ∀ i, M (row i) (col i) ≠ 0)
    (hzero : ∀ i j, key i < key j → M (row i) (col j) = 0) :
    M.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).2 hdet
  have hrow (i : R) : (∑ j : R, M i j * v j) = 0 := by
    have he := congrFun hmul i
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using he
  have hkill : ∀ k : ℕ, ∀ i : Fin n, key i = k → v (col i) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro i hi
        have hsingle :
            (∑ j : R, M (row i) j * v j) = M (row i) (col i) * v (col i) := by
          apply Finset.sum_eq_single (col i)
          · intro b hb hne
            by_cases hbr : b ∈ Set.range col
            · obtain ⟨j, rfl⟩ := hbr
              have hnekey : key j ≠ key i := by
                intro he
                exact hne (congrArg col (hkey he))
              rcases lt_or_gt_of_ne hnekey with hlt | hgt
              · have hk : key j < k := by omega
                rw [ih (key j) hk j rfl, mul_zero]
              · rw [hzero i j hgt, zero_mul]
            · have hri : row i ≠ b := by
                intro he
                apply hbr
                rw [← he, ← hrange]
                exact ⟨i, rfl⟩
              rw [houtside (row i) b hbr, if_neg hri, zero_mul]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        have hp : M (row i) (col i) * v (col i) = 0 :=
          hsingle.symm.trans (hrow (row i))
        exact (mul_eq_zero.mp hp).resolve_left (hdiag i)
  apply hv
  funext r
  change v r = 0
  by_cases hr : r ∈ Set.range col
  · obtain ⟨i, rfl⟩ := hr
    exact hkill (key i) i rfl
  · have hsingle : (∑ j : R, M r j * v j) = M r r * v r := by
      apply Finset.sum_eq_single r
      · intro b hb hne
        by_cases hbr : b ∈ Set.range col
        · obtain ⟨i, rfl⟩ := hbr
          rw [hkill (key i) i rfl, mul_zero]
        · rw [houtside r b hbr, if_neg (Ne.symm hne), zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hp : M r r * v r = 0 := hsingle.symm.trans (hrow r)
    simpa [houtside r r hr] using hp

#print axioms det_ne_zero_of_ordered_path

end MatroidGap
