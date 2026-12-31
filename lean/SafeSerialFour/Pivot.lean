import SafeSerialFour.RankTwo

open Matrix
open scoped BigOperators

namespace SafeSerialFour
noncomputable section

variable {K J L : Type*} [Field K]

/-- Schur complement of one active target row and donor, retaining all
donor labels (the pivot label is now a zero column and row). -/
def pivotA {n : ℕ} (A : Matrix (Fin (n+1)) J K) (i : Fin (n+1)) (g : J) :
    Matrix (Fin n) J K :=
  fun j h => A (i.succAbove j) h - (A (i.succAbove j) g / A i g) * A i h

def pivotB {n : ℕ} (B : Matrix J (Fin (n+1)) K) (i : Fin (n+1)) (g : J) :
    Matrix J (Fin n) K :=
  fun h j => B h (i.succAbove j) - B h i * (B g (i.succAbove j) / B g i)

def pivotLeft {n : ℕ} (A : Matrix (Fin (n+1)) J K) (i : Fin (n+1)) (g : J) :
    Matrix (Fin n) (Fin (n+1)) K :=
  fun j r => (if r = i.succAbove j then 1 else 0) -
    (if r = i then A (i.succAbove j) g / A i g else 0)

def pivotRight {n : ℕ} (B : Matrix J (Fin (n+1)) K) (i : Fin (n+1)) (g : J) :
    Matrix (Fin (n+1)) (Fin n) K :=
  fun r j => (if r = i.succAbove j then 1 else 0) -
    (if r = i then B g (i.succAbove j) / B g i else 0)

theorem pivotLeft_mul_apply {n : ℕ} (A : Matrix (Fin (n+1)) J K)
    (i : Fin (n+1)) (g : J) (M : Matrix (Fin (n+1)) L K)
    (j : Fin n) (h : L) :
    (pivotLeft A i g * M) j h =
      M (i.succAbove j) h - (A (i.succAbove j) g / A i g) * M i h := by
  classical
  simp [Matrix.mul_apply, pivotLeft, sub_mul, ite_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq']

theorem mul_pivotRight_apply {n : ℕ} (B : Matrix J (Fin (n+1)) K)
    (i : Fin (n+1)) (g : J) (M : Matrix L (Fin (n+1)) K)
    (h : L) (j : Fin n) :
    (M * pivotRight B i g) h j =
      M h (i.succAbove j) - M h i * (B g (i.succAbove j) / B g i) := by
  classical
  simp [Matrix.mul_apply, pivotRight, mul_sub, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_ite_eq']

theorem pivotA_eq_left {n : ℕ} (A : Matrix (Fin (n+1)) J K) (i : Fin (n+1)) (g : J) :
    pivotA A i g = pivotLeft A i g * A := by
  ext j h
  exact (pivotLeft_mul_apply A i g A j h).symm

theorem pivotB_eq_right {n : ℕ} (B : Matrix J (Fin (n+1)) K) (i : Fin (n+1)) (g : J) :
    pivotB B i g = B * pivotRight B i g := by
  ext h j
  exact (mul_pivotRight_apply B i g B h j).symm

theorem pivotA_self {n : ℕ} (A : Matrix (Fin (n+1)) J K) (i : Fin (n+1))
    (g : J) (ha : A i g ≠ 0) (j : Fin n) : pivotA A i g j g = 0 := by
  unfold pivotA
  field_simp [ha] <;> ring

theorem pivotB_self {n : ℕ} (B : Matrix J (Fin (n+1)) K) (i : Fin (n+1))
    (g : J) (hb : B g i ≠ 0) (j : Fin n) : pivotB B i g g j = 0 := by
  unfold pivotB
  field_simp [hb] <;> ring

theorem pivot_product_apply {n : ℕ} [Fintype J]
    (A : Matrix (Fin (n+1)) J K) (B : Matrix J (Fin (n+1)) K)
    (hAB : A*B=1) (i : Fin (n+1)) (g : J) (j l : Fin n) :
    (pivotA A i g * pivotB B i g) j l =
      (if j=l then 1 else 0) +
        (A (i.succAbove j) g / A i g) * (B g (i.succAbove l) / B g i) := by
  rw [pivotA_eq_left, pivotB_eq_right]
  have he : (pivotLeft A i g * A) * (B * pivotRight B i g) =
      pivotLeft A i g * pivotRight B i g := by
    calc
      _ = pivotLeft A i g * ((A*B) * pivotRight B i g) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAB, Matrix.one_mul]
  rw [he, pivotLeft_mul_apply]
  simp [pivotRight, Fin.succAbove_ne, Ne.symm (i.succAbove_ne l),
    Fin.succAbove_right_inj]

def donorTrace {n : ℕ} (A : Matrix (Fin n) J K) (B : Matrix J (Fin n) K) (g : J) : K :=
  ∑ i, A i g * B g i

theorem pivot_det_three [Fintype J] (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hAB : A*B=1) (i : Fin 3) (g : J) (ha : A i g ≠ 0) (hb : B g i ≠ 0) :
    (pivotA A i g * pivotB B i g).det = donorTrace A B g / (A i g * B g i) := by
  rw [Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [pivot_product_apply A B hAB, h01, h10]
  rw [donorTrace, Fin.sum_univ_succAbove _ i, Fin.sum_univ_two]
  field_simp [ha,hb]
  <;> ring

theorem pivotA_nonzero_of_not_proportional {n : ℕ}
    (A : Matrix (Fin (n+1)) J K) (i : Fin (n+1)) (g h : J)
    (ha : A i g ≠ 0) (hn : ¬∃ c : K, ∀ j, A j h = c * A j g) :
    ∃ j, pivotA A i g j h ≠ 0 := by
  by_contra hh
  push_neg at hh
  apply hn
  refine ⟨A i h / A i g, ?_⟩
  intro j
  by_cases hji : j=i
  · subst j
    field_simp [ha]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
    have he := hh l
    unfold pivotA at he
    rw [sub_eq_zero.mp he]
    ring

theorem pivotB_nonzero_of_not_proportional {n : ℕ}
    (B : Matrix J (Fin (n+1)) K) (i : Fin (n+1)) (g h : J)
    (hb : B g i ≠ 0) (hn : ¬∃ c : K, ∀ j, B h j = c * B g j) :
    ∃ j, pivotB B i g h j ≠ 0 := by
  by_contra hh
  push_neg at hh
  apply hn
  refine ⟨B h i / B g i, ?_⟩
  intro j
  by_cases hji : j=i
  · subst j
    field_simp [hb]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
    have he := hh l
    unfold pivotB at he
    rw [sub_eq_zero.mp he]
    ring

end
end SafeSerialFour

#print axioms SafeSerialFour.pivot_product_apply
#print axioms SafeSerialFour.pivot_det_three
#print axioms SafeSerialFour.pivotA_nonzero_of_not_proportional
#print axioms SafeSerialFour.pivotB_nonzero_of_not_proportional
