import SafeSerialFour.SafeCharFour
import SafeSerialFour.PairObstruction
import SafeSerialFour.RankThreeFlag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type*} [Field K]

def basisVec {n : ℕ} (j : Fin n) : Fin n → K := fun i => if i=j then 1 else 0

def fourCols (a b c d : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => (![a,b,c,d] : Fin 4 → Fin 4 → K) j i

@[simp] theorem fourCols_zero (a b c d : Fin 4 → K) (i) : fourCols a b c d i 0 = a i := rfl
@[simp] theorem fourCols_one (a b c d : Fin 4 → K) (i) : fourCols a b c d i 1 = b i := rfl
@[simp] theorem fourCols_two (a b c d : Fin 4 → K) (i) : fourCols a b c d i 2 = c i := rfl
@[simp] theorem fourCols_three (a b c d : Fin 4 → K) (i) : fourCols a b c d i 3 = d i := rfl

theorem det_first_unit {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ i, M i 0 = basisVec 0 i) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  classical
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single 0]
  · simp [h,basisVec,Fin.succAbove_zero]
  · intro i _ hi
    simp [h,basisVec,hi]
  · simp

theorem det_last_unit {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : ∀ i, M i (Fin.last n) = basisVec (Fin.last n) i) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  classical
  rw [Matrix.det_succ_column M (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [h,basisVec,Fin.succAbove_last,pow_add]
    rw [←mul_pow]
    simp
  · intro i _ hi
    simp [h,basisVec,hi]
  · simp

theorem det_first_two (x y : Fin 4 → K) :
    (fourCols (basisVec 0) (basisVec 1) x y).det = x 2*y 3-y 2*x 3 := by
  rw [det_first_unit _ (fun i => rfl)]
  have h : ∀ i : Fin 3, ((fourCols (basisVec 0) (basisVec 1) x y).submatrix Fin.succ Fin.succ) i 0 =
      basisVec 0 i := by
    intro i
    fin_cases i <;> simp [basisVec,Matrix.submatrix_apply,fourCols]
  rw [det_first_unit _ h,Matrix.det_fin_two]
  rfl

theorem det_last_two (x y : Fin 4 → K) :
    (fourCols x y (basisVec 2) (basisVec 3)).det = x 0*y 1-y 0*x 1 := by
  have h1 : ∀ i : Fin 4, fourCols x y (basisVec 2) (basisVec 3) i (Fin.last 3) =
      basisVec (Fin.last 3) i := by intro i; rfl
  rw [det_last_unit _ h1]
  have h2 : ∀ i : Fin 3, ((fourCols x y (basisVec 2) (basisVec 3)).submatrix Fin.castSucc Fin.castSucc)
      i (Fin.last 2) = basisVec (Fin.last 2) i := by
    intro i
    fin_cases i <;> simp [basisVec,Matrix.submatrix_apply,fourCols]
  rw [det_last_unit _ h2,Matrix.det_fin_two]
  rfl

theorem fourCols_mul (M : Matrix (Fin 4) (Fin 4) K) (x y z w : Fin 4 → K) :
    M * fourCols x y z w = fourCols (M.mulVec x) (M.mulVec y) (M.mulVec z) (M.mulVec w) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]

theorem mulVec_basis (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    M.mulVec (basisVec j) = fun i => M i j := by
  funext i
  change (∑ x, M i x * (if x=j then 1 else 0)) = _
  simp

theorem row_perm_det_ne_zero [SafeCharFour K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (e : Equiv.Perm (Fin n)) :
    (M.submatrix e id).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [Matrix.det_permute]
  have hs : (↑(↑(Equiv.Perm.sign e):ℤ):K) ≠ 0 :=
    intUnit_cast_ne_zero (K:=K) (Equiv.Perm.sign e)
  exact ⟨fun h hM => h (by rw [hM,mul_zero]),mul_ne_zero hs⟩

theorem fourCols_reindex (a b c d : Fin 4 → K) (e : Equiv.Perm (Fin 4)) :
    (fourCols a b c d).submatrix e id =
      fourCols (a ∘ e) (b ∘ e) (c ∘ e) (d ∘ e) := by
  ext i j
  fin_cases j <;> rfl

theorem basisVec_comp {e : Equiv.Perm (Fin 4)} {i j : Fin 4} (h : e i=j) :
    basisVec (K:=K) j ∘ e = basisVec i := by
  funext k
  change (if e k=j then (1:K) else 0) = if k=i then 1 else 0
  congr 1
  exact propext ⟨fun hh => e.injective (hh.trans h.symm),fun hh=>hh ▸ h⟩

/-- Appending the two omitted coordinate units tests exactly a two-row minor. -/
theorem fourCols_external_two_ne_zero [SafeCharFour K]
    (x y : Fin 4 → K) {i j k l : Fin 4}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    (fourCols x y (basisVec k) (basisVec l)).det ≠ 0 ↔
      x i*y j-y i*x j ≠ 0 := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four i j k l hij hik hil hjk hjl hkl
  rw [←row_perm_det_ne_zero _ e,fourCols_reindex,basisVec_comp he2,basisVec_comp he3,
    det_last_two]
  simp [he0,he1]

/-- Appending one omitted coordinate unit tests exactly a three-row minor. -/
theorem fourCols_external_three_ne_zero [SafeCharFour K]
    (x y z : Fin 4 → K) {i j k l : Fin 4}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    (fourCols x y z (basisVec l)).det ≠ 0 ↔
      (Matrix.of (fun (r c : Fin 3) => (![x,y,z] : Fin 3 → Fin 4 → K) c (![i,j,k] r))).det ≠ 0 := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four i j k l hij hik hil hjk hjl hkl
  rw [←row_perm_det_ne_zero _ e,fourCols_reindex,basisVec_comp he3,
    det_last_unit _ (fun i => rfl)]
  have hh : (fourCols (x ∘ e) (y ∘ e) (z ∘ e) (basisVec 3)).submatrix Fin.castSucc Fin.castSucc =
    Matrix.of (fun (r c : Fin 3) => (![x,y,z] : Fin 3 → Fin 4 → K) c (![i,j,k] r)) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.submatrix_apply,he0,he1,he2,fourCols]
  rw [hh]

end
end SafeSerialFour

#print axioms SafeSerialFour.det_first_two
#print axioms SafeSerialFour.fourCols_external_two_ne_zero
#print axioms SafeSerialFour.fourCols_external_three_ne_zero
