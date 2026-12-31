import SafeSerialFour.SafeCharFour
import SafeSerialFour.Pivot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

open Matrix
open scoped BigOperators

namespace SafeSerialFour
noncomputable section

variable {K J : Type*} [Field K] [Fintype J]

def HasSerialPivot3 (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) : Prop :=
  ∃ (i : Fin 3) (g : J), A i g ≠ 0 ∧ B g i ≠ 0 ∧
    Serial2 (pivotA A i g) (pivotB B i g)

private theorem dense_of_opposites (alpha : Fin 3 → K) (ht : (∑ i, alpha i) ≠ 0)
    (hop : ∀ i, alpha i ≠ 0 → ∃ j, j ≠ i ∧ alpha j = -alpha i) :
    ∀ i, alpha i ≠ 0 := by
  intro k hk
  obtain ⟨i,hi⟩ : ∃ i, alpha i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact ht (Fintype.sum_eq_zero _ hn)
  obtain ⟨j,hji,hj⟩ := hop i hi
  have hik : i ≠ k := fun h => hi (by simpa [h] using hk)
  have hjne : alpha j ≠ 0 := by rw [hj]; exact neg_ne_zero.mpr hi
  have hjk : j ≠ k := fun h => hjne (by simpa [h] using hk)
  have hs : (∑ a, alpha a) = alpha i + alpha j + alpha k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [Fin.sum_univ_three] <;> ring
  apply ht
  rw [hs,hj,hk]
  ring

private theorem fin3_const_of_shared (r : Fin 3 → K)
    (hn : ∀ i, ∃ j, j ≠ i ∧ r j = r i) : ∀ i, r i = r 0 := by
  obtain ⟨j0,hj0,he0⟩ := hn 0
  have h0 : r 1 = r 0 ∨ r 2 = r 0 := by
    fin_cases j0
    · exact False.elim (hj0 rfl)
    · exact Or.inl he0
    · exact Or.inr he0
  obtain ⟨j1,hj1,he1⟩ := hn 1
  have h1 : r 0 = r 1 ∨ r 2 = r 1 := by
    fin_cases j1
    · exact Or.inl he1
    · exact False.elim (hj1 rfl)
    · exact Or.inr he1
  obtain ⟨j2,hj2,he2⟩ := hn 2
  have h2 : r 0 = r 2 ∨ r 1 = r 2 := by
    fin_cases j2
    · exact Or.inl he2
    · exact Or.inr he2
    · exact False.elim (hj2 rfl)
  have h10 : r 1 = r 0 := by
    rcases h0 with H | H
    · exact H
    · rcases h1 with H' | H'
      · exact H'.symm
      · exact H'.symm.trans H
  have h20 : r 2 = r 0 := by
    rcases h2 with H | H
    · exact H.symm
    · exact H.symm.trans h10
  intro i
  fin_cases i
  · rfl
  · exact h10
  · exact h20

theorem sum_donorTrace_three (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hAB : A*B=1) : (∑ g, donorTrace A B g) = (3 : K) := by
  unfold donorTrace
  rw [Finset.sum_comm]
  change (∑ i : Fin 3, (A*B) i i) = _
  rw [hAB]
  norm_num [Matrix.one_apply, Fin.sum_univ_three]

/-- Over characteristic zero, a rectangular rank-three identity frame
has a genuine first pivot followed by a compatible active residual pair. -/
theorem exists_serial_pivot3 [SafeCharFour K] (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hAB : A*B=1) : HasSerialPivot3 A B := by
  classical
  by_contra hNo
  obtain ⟨g,ht⟩ : ∃ g, donorTrace A B g ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hz : (∑ g, donorTrace A B g) = 0 := Fintype.sum_eq_zero _ hn
    rw [sum_donorTrace_three A B hAB] at hz
    exact (SafeCharFour.three_ne (K:=K)) hz
  let alpha : Fin 3 → K := fun i => A i g * B g i
  have hOpp (i : Fin 3) (hi : alpha i ≠ 0) :
      ∃ j, j ≠ i ∧ alpha j = -alpha i := by
    have ha : A i g ≠ 0 := (mul_ne_zero_iff.mp hi).1
    have hb : B g i ≠ 0 := (mul_ne_zero_iff.mp hi).2
    have hNo2 : ¬Serial2 (pivotA A i g) (pivotB B i g) :=
      fun h => hNo ⟨i,g,ha,hb,h⟩
    have hdet : (pivotA A i g * pivotB B i g).det ≠ 0 := by
      rw [pivot_det_three A B hAB i g ha hb]
      exact div_ne_zero ht (mul_ne_zero ha hb)
    have hz := diagonal_zero_of_noSerial2 hNo2 hdet
    have hp : ∃ r : Fin 2, (pivotA A i g * pivotB B i g) r r = 0 := by
      rcases hz with H | H
      · exact ⟨0,H⟩
      · exact ⟨1,H⟩
    obtain ⟨r,hr⟩ := hp
    refine ⟨i.succAbove r,i.succAbove_ne r,?_⟩
    rw [pivot_product_apply A B hAB] at hr
    simp only [if_true] at hr
    dsimp [alpha]
    field_simp [ha,hb] at hr
    linear_combination hr
  have hDense : ∀ i, alpha i ≠ 0 := dense_of_opposites alpha ht hOpp
  have hDenseA (i : Fin 3) : A i g ≠ 0 := (mul_ne_zero_iff.mp (hDense i)).1
  have hDenseB (i : Fin 3) : B g i ≠ 0 := (mul_ne_zero_iff.mp (hDense i)).2
  have hAll (d : J) :
      (∃ c : K, ∀ j, A j d = c * A j g) ∨ (∃ e : K, ∀ j, B d j = e * B g j) := by
    by_contra hn
    have hna : ¬∃ c : K, ∀ j, A j d = c * A j g := fun H => hn (Or.inl H)
    have hnb : ¬∃ e : K, ∀ j, B d j = e * B g j := fun H => hn (Or.inr H)
    let r : Fin 3 → K := fun j => A j d / A j g
    have hshare (i : Fin 3) : ∃ j, j ≠ i ∧ r j = r i := by
      have ha := hDenseA i
      have hb := hDenseB i
      have hNo2 : ¬Serial2 (pivotA A i g) (pivotB B i g) :=
        fun h => hNo ⟨i,g,ha,hb,h⟩
      have hdet : (pivotA A i g * pivotB B i g).det ≠ 0 := by
        rw [pivot_det_three A B hAB i g ha hb]
        exact div_ne_zero ht (mul_ne_zero ha hb)
      have hBil : IsBilateral (pivotA A i g) (pivotB B i g) d :=
        ⟨pivotA_nonzero_of_not_proportional A i g d ha hna,
          pivotB_nonzero_of_not_proportional B i g d hb hnb⟩
      have hp := pure2_of_noSerial2 hNo2 (compatible2_of_det_mul_ne_zero hdet) hBil
      have hz : ∃ j : Fin 2, pivotA A i g j d = 0 := by
        rcases hp.1 with H | H
        · exact ⟨0,H⟩
        · exact ⟨1,H⟩
      obtain ⟨j,hj⟩ := hz
      refine ⟨i.succAbove j,i.succAbove_ne j,?_⟩
      unfold pivotA at hj
      dsimp [r]
      rw [sub_eq_zero.mp hj]
      field_simp [ha,hDenseA (i.succAbove j)]
    have hconst := fin3_const_of_shared r hshare
    apply hna
    refine ⟨r 0, ?_⟩
    intro j
    calc
      A j d = (A j d / A j g) * A j g := (div_mul_cancel₀ _ (hDenseA j)).symm
      _ = r 0 * A j g := by rw [show A j d / A j g = r j from rfl, hconst j]
  have hex (d : J) : ∃ c e : K, ∀ i j,
      A i d * B d j = A i g * (c * B d j) + (e * A i d) * B g j := by
    rcases hAll d with ⟨c,hc⟩ | ⟨e,he⟩
    · refine ⟨c,0,?_⟩
      intro i j
      rw [hc i]
      ring
    · refine ⟨0,e,?_⟩
      intro i j
      rw [he j]
      ring
  choose c e hxy using hex
  let RR : Fin 3 → K := fun j => ∑ d, c d * B d j
  let CC : Fin 3 → K := fun i => ∑ d, e d * A i d
  let M : Matrix (Fin 3) (Fin 3) K := fun i j => A i g * RR j + CC i * B g j
  have hM : A*B=M := by
    ext i j
    simp only [Matrix.mul_apply, M, RR, CC]
    simp_rw [hxy]
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.sum_mul]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    dsimp [M]
    ring
  rw [←hM,hAB,Matrix.det_one] at hdet
  exact one_ne_zero hdet

end
end SafeSerialFour

#print axioms SafeSerialFour.sum_donorTrace_three
#print axioms SafeSerialFour.exists_serial_pivot3
