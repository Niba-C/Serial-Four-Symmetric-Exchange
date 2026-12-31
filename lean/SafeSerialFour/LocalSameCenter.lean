import SafeSerialFour.SafeCharFour
import SafeSerialFour.LocalMatching
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

structure SameCenterShape (A B : Matrix (Fin 3) (Fin 3) K)
    (c i j g h d : Fin 3) : Prop where
  A_indep : minorA3 A c i g h≠0
  B_indep : minorB3 B c j g h≠0
  A_jg : A j g=0
  A_jh : A j h=0
  B_gi : B g i=0
  B_hi : B h i=0
  A_cd : A c d=0
  A_id : A i d=0
  A_jd : A j d≠0
  B_dc : B d c=0
  B_di : B d i≠0
  B_dj : B d j=0

theorem independent_A_zero_B {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) {c i g h : Fin 3}
    (hg : A c g*B g c≠0) (hh : A c h*B h c≠0)
    (hgi : A i g*B g i=0) (hhi : A i h*B h i=0)
    (ha : minorA3 A c i g h≠0) : B g i=0∧B h i=0 := by
  have hb := (mul_eq_zero.mp (noLocal_product hNo (Or.inl hg))).resolve_left ha
  have hBg : B g i=0 := by
    by_contra hne
    have hBh : B h i≠0 := by
      intro hz
      unfold minorB3 at hb
      rw [hz,mul_zero,zero_sub,neg_eq_zero] at hb
      exact mul_ne_zero hne (mul_ne_zero_iff.mp hh).2 hb
    have hAg := (mul_eq_zero.mp hgi).resolve_right hne
    have hAh := (mul_eq_zero.mp hhi).resolve_right hBh
    exact ha (by simp [minorA3,hAg,hAh])
  have hBh : B h i=0 := by
    unfold minorB3 at hb
    rw [hBg,zero_mul,sub_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left (mul_ne_zero_iff.mp hg).2
  exact ⟨hBg,hBh⟩

theorem independent_B_zero_A {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) {c i g h : Fin 3}
    (hg : A c g*B g c≠0) (hh : A c h*B h c≠0)
    (hgi : A i g*B g i=0) (hhi : A i h*B h i=0)
    (hb : minorB3 B c i g h≠0) : A i g=0∧A i h=0 := by
  apply independent_A_zero_B (A:=B.transpose) (B:=A.transpose) (noLocal_transpose hNo)
    (by simpa [mul_comm] using hg) (by simpa [mul_comm] using hh)
    (by simpa [mul_comm] using hgi) (by simpa [mul_comm] using hhi)
  simpa [minorA3,minorB3,mul_comm] using hb

theorem local_same_center_orient [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    {c i j g h d : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (hgh : g≠h) (hgd : g≠d) (hhd : h≠d)
    (hg : A c g*B g c≠0) (hh : A c h*B h c≠0)
    (hgi : A i g*B g i=0) (hhi : A i h*B h i=0)
    (hgj : A j g*B g j=0) (hhj : A j h*B h j=0)
    (hAi : minorA3 A c i g h≠0) :
    SameCenterShape A B c i j g h d := by
  obtain ⟨hBgi,hBhi⟩ := independent_A_zero_B hNo hg hh hgi hhi hAi
  have hBj : minorB3 B c j g h≠0 := by
    have he : (B.submatrix ![g,h,d] ![c,i,j]).det= -B d i*minorB3 B c j g h := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,hBgi,hBhi,minorB3]
      ring
    have hn := det_reorder3_ne B hB hgh hgd hhd hci hcj hij
    rw [he] at hn
    exact (mul_ne_zero_iff.mp hn).2
  have hBdi : B d i≠0 := by
    have he : (B.submatrix ![g,h,d] ![c,i,j]).det= -B d i*minorB3 B c j g h := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,hBgi,hBhi,minorB3]
      ring
    have hn := det_reorder3_ne B hB hgh hgd hhd hci hcj hij
    rw [he] at hn
    exact neg_ne_zero.mp (mul_ne_zero_iff.mp hn).1
  obtain ⟨hAjg,hAjh⟩ := independent_B_zero_A hNo hg hh hgj hhj hBj
  have hAjd : A j d≠0 := by
    have he : (A.submatrix ![c,i,j] ![g,h,d]).det= A j d*minorA3 A c i g h := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,hAjg,hAjh,minorA3]
      ring
    have hn := det_reorder3_ne A hA hci hcj hij hgh hgd hhd
    rw [he] at hn
    exact (mul_ne_zero_iff.mp hn).1
  have hma1 : minorA3 A c i g d=0 := by
    apply (mul_eq_zero.mp (noLocal_product hNo (Or.inl hg))).resolve_right
    simp [minorB3,hBgi,hBdi,(mul_ne_zero_iff.mp hg).2]
  have hma2 : minorA3 A c i h d=0 := by
    apply (mul_eq_zero.mp (noLocal_product hNo (Or.inl hh))).resolve_right
    simp [minorB3,hBhi,hBdi,(mul_ne_zero_iff.mp hh).2]
  have hAcd : A c d=0 := by
    by_contra hn
    have he : A c d*minorA3 A c i g h=0 := by
      unfold minorA3 at hma1 hma2 ⊢
      linear_combination A c h*hma1-A c g*hma2
    exact mul_ne_zero hn hAi he
  have hAid : A i d=0 := by
    unfold minorA3 at hma1
    rw [hAcd,zero_mul,sub_zero] at hma1
    exact (mul_eq_zero.mp hma1).resolve_left (mul_ne_zero_iff.mp hg).1
  have hmb1 : minorB3 B c j g d=0 := by
    apply (mul_eq_zero.mp (noLocal_product hNo (Or.inl hg))).resolve_left
    simp [minorA3,hAjg,hAjd,(mul_ne_zero_iff.mp hg).1]
  have hmb2 : minorB3 B c j h d=0 := by
    apply (mul_eq_zero.mp (noLocal_product hNo (Or.inl hh))).resolve_left
    simp [minorA3,hAjh,hAjd,(mul_ne_zero_iff.mp hh).1]
  have hBdc : B d c=0 := by
    by_contra hn
    have he : B d c*minorB3 B c j g h=0 := by
      unfold minorB3 at hmb1 hmb2 ⊢
      linear_combination B h c*hmb1-B g c*hmb2
    exact mul_ne_zero hn hBj he
  have hBdj : B d j=0 := by
    unfold minorB3 at hmb1
    rw [hBdc,mul_zero,sub_zero] at hmb1
    exact (mul_eq_zero.mp hmb1).resolve_left (mul_ne_zero_iff.mp hg).2
  exact ⟨hAi,hBj,hAjg,hAjh,hBgi,hBhi,hAcd,hAid,hAjd,hBdc,hBdi,hBdj⟩

/-- Exact two-at-common-center local shape, even if the third donor is
inactive. The active-off-center assumptions are needed only on these two
labels. -/
theorem local_same_center_shape [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    {c i j g h d : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (hgh : g≠h) (hgd : g≠d) (hhd : h≠d)
    (hg : A c g*B g c≠0) (hh : A c h*B h c≠0)
    (hgi : A i g*B g i=0) (hhi : A i h*B h i=0)
    (hgj : A j g*B g j=0) (hhj : A j h*B h j=0) :
    SameCenterShape A B c i j g h d∨SameCenterShape A B c j i g h d := by
  by_cases hAi : minorA3 A c i g h≠0
  · exact Or.inl (local_same_center_orient A B hA hB hNo hci hcj hij hgh hgd hhd hg hh hgi hhi hgj hhj hAi)
  · have hAj : minorA3 A c j g h≠0 := by
      by_contra hn
      have he := det_minorA3 A c i j g h d
      have hAi' : minorA3 A c i g h=0 := not_not.mp hAi
      have hAj' : minorA3 A c j g h=0 := hn
      rw [hAi',hAj',zero_mul,mul_zero,sub_self] at he
      exact mul_ne_zero (mul_ne_zero_iff.mp hg).1
        (det_reorder3_ne A hA hci hcj hij hgh hgd hhd) he.symm
    exact Or.inr (local_same_center_orient A B hA hB hNo hcj hci (Ne.symm hij)
      hgh hgd hhd hg hh hgj hhj hgi hhi hAj)

theorem local_same_center_impossible [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    (hActive : ∀ g,∃ i,A i g*B g i≠0)
    {c g h : Fin 3} (hgh : g≠h) (hg : A c g*B g c≠0) (hh : A c h*B h c≠0) : False := by
  obtain ⟨i,j,hci,hcj,hij⟩ := exists_other_labels3 c
  obtain ⟨d,hgd,hhd⟩ := exists_third3 g h hgh
  have hZero {e t : Fin 3} (ht : c≠t) (he : A c e*B e c≠0) : A t e*B e t=0 := by
    by_contra hn
    obtain ⟨u,hcu,htu⟩ := exists_third3 c t ht
    exact local_two_active_impossible A B hA hB hNo hActive ht hcu htu he hn
  obtain ⟨t,hact⟩ := hActive d
  have hall : t=c∨t=i∨t=j := by fin_cases t <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> simp_all
  rcases local_same_center_shape A B hA hB hNo hci hcj hij hgh hgd hhd hg hh
    (hZero hci hg) (hZero hci hh) (hZero hcj hg) (hZero hcj hh) with S|S
  · rcases hall with he|he|he
    · exact hact (by rw [he,S.A_cd,zero_mul])
    · exact hact (by rw [he,S.A_id,zero_mul])
    · exact hact (by rw [he,S.B_dj,mul_zero])
  · rcases hall with he|he|he
    · exact hact (by rw [he,S.A_cd,zero_mul])
    · exact hact (by rw [he,S.B_dj,mul_zero])
    · exact hact (by rw [he,S.A_id,zero_mul])

end
end SafeSerialFour

#print axioms SafeSerialFour.local_same_center_shape
#print axioms SafeSerialFour.local_same_center_impossible
