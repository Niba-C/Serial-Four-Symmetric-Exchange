import SafeSerialFour.SafeCharFour
import SafeSerialFour.LocalSameCenter

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

/-- On a diagonal active matching, each pair is reciprocal in precisely
one factor, and the opposite factor is zero off the diagonal there. -/
theorem local_pair_color {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) (hDiag : ∀ i,A i i*B i i≠0)
    (hOff : ∀ i j,i≠j→A i j*B j i=0) {i j : Fin 3} (hij : i≠j) :
    (A i j*A j i=A i i*A j j∧B i j=0∧B j i=0)∨
    (B i j*B j i=B i i*B j j∧A i j=0∧A j i=0) := by
  have h := noLocal_product hNo (i:=i) (j:=j) (g:=i) (h:=j) (Or.inl (hDiag i))
  rcases mul_eq_zero.mp h with h|h
  · have he : A i j*A j i=A i i*A j j := (sub_eq_zero.mp h).symm
    have ha : A i j*A j i≠0 := by
      rw [he]; exact mul_ne_zero (mul_ne_zero_iff.mp (hDiag i)).1 (mul_ne_zero_iff.mp (hDiag j)).1
    exact Or.inl ⟨he,(mul_eq_zero.mp (hOff j i (Ne.symm hij))).resolve_left (mul_ne_zero_iff.mp ha).2,
      (mul_eq_zero.mp (hOff i j hij)).resolve_left (mul_ne_zero_iff.mp ha).1⟩
  · have he : B i j*B j i=B i i*B j j := (sub_eq_zero.mp h).symm
    have hb : B i j*B j i≠0 := by
      rw [he]; exact mul_ne_zero (mul_ne_zero_iff.mp (hDiag i)).2 (mul_ne_zero_iff.mp (hDiag j)).2
    exact Or.inr ⟨he,(mul_eq_zero.mp (hOff i j hij)).resolve_right (mul_ne_zero_iff.mp hb).2,
      (mul_eq_zero.mp (hOff j i (Ne.symm hij))).resolve_right (mul_ne_zero_iff.mp hb).1⟩

structure MonoSide3 (A B : Matrix (Fin 3) (Fin 3) K) : Prop where
  diagonal : ∀ i j,i≠j→A i j=0
  reciprocal : ∀ i j,i≠j→B i j*B j i=B i i*B j j

theorem mono_of_three_colors {A B : Matrix (Fin 3) (Fin 3) K}
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    (hDiag : ∀ i,A i i*B i i≠0) (hOff : ∀ i j,i≠j→A i j*B j i=0) :
    MonoSide3 A B∨MonoSide3 B.transpose A.transpose := by
  have p01 := local_pair_color hNo hDiag hOff (i:=0) (j:=1) (by decide)
  have p02 := local_pair_color hNo hDiag hOff (i:=0) (j:=2) (by decide)
  have p12 := local_pair_color hNo hDiag hOff (i:=1) (j:=2) (by decide)
  rcases p01 with h01|h01 <;> rcases p02 with h02|h02 <;> rcases p12 with h12|h12
  · right
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.transpose_apply]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.transpose_apply,mul_comm] <;> linear_combination h01.1
  · exfalso; apply hB
    rw [Matrix.det_fin_three]
    simp [h01.2.1,h01.2.2,h02.2.1,h02.2.2]
    linear_combination -B 0 0*h12.1
  · exfalso; apply hB
    rw [Matrix.det_fin_three]
    simp [h01.2.1,h01.2.2,h12.2.1,h12.2.2]
    linear_combination -B 1 1*h02.1
  · exfalso; apply hA
    rw [Matrix.det_fin_three]
    simp [h02.2.1,h02.2.2,h12.2.1,h12.2.2]
    linear_combination -A 2 2*h01.1
  · exfalso; apply hB
    rw [Matrix.det_fin_three]
    simp [h02.2.1,h02.2.2,h12.2.1,h12.2.2]
    linear_combination -B 2 2*h01.1
  · exfalso; apply hA
    rw [Matrix.det_fin_three]
    simp [h01.2.1,h01.2.2,h12.2.1,h12.2.2]
    linear_combination -A 1 1*h02.1
  · exfalso; apply hA
    rw [Matrix.det_fin_three]
    simp [h01.2.1,h01.2.2,h02.2.1,h02.2.2]
    linear_combination -A 0 0*h12.1
  · left
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [mul_comm] <;> linear_combination h01.1

/-- Local perfect matching and monomial side, with the original donor
order fixed and one permutation of the three target rows. -/
theorem local_perfect_matching [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    (hActive : ∀ g,∃ i,A i g*B g i≠0) :
    ∃ e : Equiv.Perm (Fin 3),
      (∀ i,A (e i) i*B i (e i)≠0) ∧
      (∀ i j,i≠j→A (e i) j*B j (e i)=0) ∧
      (MonoSide3 (A.submatrix e id) (B.submatrix id e)∨
        MonoSide3 (B.submatrix id e).transpose (A.submatrix e id).transpose) := by
  classical
  choose f hf using hActive
  have hfInj : Function.Injective f := by
    intro g h he
    by_contra hn
    exact local_same_center_impossible A B hA hB hNo (fun g=>⟨f g,hf g⟩) hn (hf g) (he.symm ▸ hf h)
  let e := Equiv.ofBijective f ⟨hfInj,Finite.injective_iff_surjective.mp hfInj⟩
  have hd : ∀ i,A (e i) i*B i (e i)≠0 := hf
  have ho : ∀ i j,i≠j→A (e i) j*B j (e i)=0 := by
    intro i j hij
    by_contra hn
    have he : e i≠e j := e.injective.ne hij
    obtain ⟨k,hik,hjk⟩ := exists_third3 (e i) (e j) he
    exact local_two_active_impossible A B hA hB hNo (fun g=>⟨f g,hf g⟩) he hik hjk hn (hd j)
  refine ⟨e,hd,ho,?_⟩
  exact mono_of_three_colors ((row_perm_det_ne_zero A e).mpr hA)
    ((col_perm_det_ne_zero B e).mpr hB) (noLocal_relabel hNo e (Equiv.refl _)) hd ho

end
end SafeSerialFour

#print axioms SafeSerialFour.local_perfect_matching
