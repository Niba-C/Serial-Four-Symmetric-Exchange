import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Finish

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

def NoLocalReach (A B : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ i j g h, ¬LocalReach3 A B i j g h

theorem noLocal_product {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) {i j g h : Fin 3}
    (ha : A i g*B g i≠0∨A i h*B h i≠0∨A j g*B g j≠0∨A j h*B h j≠0) :
    minorA3 A i j g h*minorB3 B i j g h=0 := by
  by_contra hn
  obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
  exact hNo i j g h ⟨hA,hB,ha⟩

theorem noLocal_transpose {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) : NoLocalReach B.transpose A.transpose := by
  intro i j g h hr
  obtain ⟨hA,hB,ha⟩ := hr
  apply hNo i j g h
  refine ⟨?_,?_,?_⟩
  · simpa [minorA3,minorB3,mul_comm] using hB
  · simpa [minorA3,minorB3,mul_comm] using hA
  · simpa [Matrix.transpose_apply,mul_comm] using ha

theorem noLocal_relabel {A B : Matrix (Fin 3) (Fin 3) K}
    (hNo : NoLocalReach A B) (e f : Equiv.Perm (Fin 3)) :
    NoLocalReach (A.submatrix e f) (B.submatrix f e) := by
  intro i j g h hr
  exact hNo (e i) (e j) (f g) (f h) hr

theorem local_two_active_impossible [SafeCharFour K] (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    (hActive : ∀ g,∃ i,A i g*B g i≠0) {i j k g : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0) : False := by
  have hk : A k g=0∧B g k=0 := by
    by_contra hn
    have he : A k g≠0∨B g k≠0 := by tauto
    obtain ⟨a,b,h,hr⟩ := dense_local3_reach_two A B hA hB hij hik hjk hi hj he
    exact hNo a b g h hr
  have hIn (d : Fin 3) : A k d*B d k=0 := by
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact hNo i k g d ⟨by simp [minorA3,hk.1,ha,(mul_ne_zero_iff.mp hi).1],
      by simp [minorB3,hk.2,hb,(mul_ne_zero_iff.mp hi).2],Or.inl hi⟩
  have haRow : ∃ h,A k h≠0 := by
    by_contra hn
    push_neg at hn
    exact hA (Matrix.det_eq_zero_of_row_eq_zero k hn)
  have hbCol : ∃ l,B l k≠0 := by
    by_contra hn
    push_neg at hn
    exact hB (Matrix.det_eq_zero_of_column_eq_zero k hn)
  obtain ⟨h,hAk⟩ := haRow
  obtain ⟨l,lBk⟩ := hbCol
  have hgh : g≠h := fun he=>hAk (he ▸ hk.1)
  have hgl : g≠l := fun he=>lBk (he ▸ hk.2)
  have hhl : h≠l := fun he=>mul_ne_zero hAk (he.symm ▸ lBk) (hIn h)
  have hBk := (mul_eq_zero.mp (hIn h)).resolve_left hAk
  have lAk := (mul_eq_zero.mp (hIn l)).resolve_right lBk
  have hma : minorA3 A i k g h≠0 := by
    simp [minorA3,hk.1,hAk,(mul_ne_zero_iff.mp hi).1]
  have hmb : minorB3 B i k g l≠0 := by
    simp [minorB3,hk.2,lBk,(mul_ne_zero_iff.mp hi).2]
  have hma0 : minorA3 A i k g l=0 := by simp [minorA3,hk.1,lAk]
  have hmb0 : minorB3 B i k g h=0 := by simp [minorB3,hk.2,hBk]
  have hla : minorA3 A i j g l≠0 := by
    intro hz
    have he := det_minorA3 A i j k g h l
    rw [hma0,hz,mul_zero,zero_mul,sub_zero] at he
    exact mul_ne_zero (mul_ne_zero_iff.mp hi).1 (det_reorder3_ne A hA hij hik hjk hgh hgl hhl) he.symm
  have hhb : minorB3 B i j g h≠0 := by
    intro hz
    have he := det_minorB3 B i j k g h l
    rw [hmb0,hz,zero_mul,mul_zero,sub_self] at he
    exact mul_ne_zero (mul_ne_zero_iff.mp hi).2 (det_reorder3_ne B hB hgh hgl hhl hij hik hjk) he.symm
  have hha : minorA3 A i j g h=0 := (mul_eq_zero.mp (noLocal_product hNo (Or.inl hi))).resolve_right hhb
  have hlb : minorB3 B i j g l=0 := (mul_eq_zero.mp (noLocal_product hNo (Or.inl hi))).resolve_left hla
  -- Every active donor is active on one of the two retained rows.
  obtain ⟨a,ha⟩ := hActive h
  obtain ⟨b,hb⟩ := hActive l
  have hall : ∀ u : Fin 3,u=i∨u=j∨u=k := by
    intro u
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases u <;> simp_all
  have hai : A i h≠0 := by
    intro hz
    have hh : A j h=0 := by
      unfold minorA3 at hha
      rw [hz,zero_mul,sub_zero] at hha
      exact (mul_eq_zero.mp hha).resolve_left (mul_ne_zero_iff.mp hi).1
    rcases hall a with he|he|he
    · exact ha (by rw [he,hz,zero_mul])
    · exact ha (by rw [he,hh,zero_mul])
    · exact ha (he.symm ▸ hIn h)
  have hbi : B l i≠0 := by
    intro hz
    have hh : B l j=0 := by
      unfold minorB3 at hlb
      rw [hz,mul_zero,sub_zero] at hlb
      exact (mul_eq_zero.mp hlb).resolve_left (mul_ne_zero_iff.mp hi).2
    rcases hall b with he|he|he
    · exact hb (by rw [he,hz,mul_zero])
    · exact hb (by rw [he,hh,mul_zero])
    · exact hb (he.symm ▸ hIn l)
  have hminA : minorA3 A i j h l≠0 := by
    intro hz
    unfold minorA3 at hha hla hz
    have he : A i h*(A i g*A j l-A i l*A j g)=0 := by
      linear_combination A i g*hz+A i l*hha
    exact mul_ne_zero hai hla he
  have hminB : minorB3 B i j h l≠0 := by
    intro hz
    unfold minorB3 at hlb hhb hz
    have he : B l i*(B g i*B h j-B g j*B h i)=0 := by
      linear_combination -B g i*hz+B h i*hlb
    exact mul_ne_zero hbi hhb he
  have ha' : A i h*B h i≠0∨A j h*B h j≠0 := by
    rcases hall a with he|he|he
    · exact Or.inl (he ▸ ha)
    · exact Or.inr (he ▸ ha)
    · exact False.elim (ha (he.symm ▸ hIn h))
  exact hNo i j h l ⟨hminA,hminB,ha'.elim Or.inl (fun h=>Or.inr (Or.inr (Or.inl h)))⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.local_two_active_impossible
