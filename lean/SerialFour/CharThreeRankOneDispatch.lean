import SerialFour.CharThreeRankOneTri

namespace SerialFour.CharThree
noncomputable section
variable {K : Type*} [Field K]

private theorem two_nonzero_of_not_pure (a : Fin 3→K)
    (h : ¬∃ i,∀ j≠i,a j=0) : ∃ i j,i≠j ∧ a i≠0 ∧ a j≠0 := by
  obtain ⟨i,hi⟩ : ∃ i,a i≠0 := by
    by_contra hh
    push_neg at hh
    exact h ⟨0,fun j _=>hh j⟩
  obtain ⟨j,hji,hj⟩ : ∃ j,j≠i ∧ a j≠0 := by
    by_contra hh
    apply h
    refine ⟨i,?_⟩
    intro j hji
    by_contra hj
    exact hh ⟨j,hji,hj⟩
  exact ⟨i,j,hji.symm,hi,hj⟩

private theorem third_coordinate (i j : Fin 3) (hij : i≠j) :
    ∃ k : Fin 3,i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) |
    exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

private theorem exhaust_three {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (z : Fin 3) : z=i ∨ z=j ∨ z=k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases z <;> simp_all

/-- Complete three-coordinate support alternative, by two supports
of size at least two and their at-most-one common coordinate. -/
theorem rankOne_support_cases (α β : Fin 3→K)
    (hOne : ∀ i j, α i*β i≠0 → α j*β j≠0 → i=j) :
    (∃ i,∀ j≠i,α j=0) ∨ (∃ i,∀ j≠i,β j=0) ∨
    ∃ s r t : Fin 3,s≠r∧s≠t∧r≠t∧α s≠0∧α r≠0∧α t=0∧β s=0∧β r≠0∧β t≠0 := by
  by_cases ha : ∃ i,∀ j≠i,α j=0
  · exact Or.inl ha
  by_cases hb : ∃ i,∀ j≠i,β j=0
  · exact Or.inr (Or.inl hb)
  obtain ⟨i,j,hij,hai,haj⟩ := two_nonzero_of_not_pure α ha
  have produce {s r : Fin 3} (hsr : s≠r) (has : α s≠0) (har : α r≠0) (hbs : β s=0) :
      ∃ s r t : Fin 3,s≠r∧s≠t∧r≠t∧α s≠0∧α r≠0∧α t=0∧β s=0∧β r≠0∧β t≠0 := by
    obtain ⟨t,hst,hrt⟩ := third_coordinate s r hsr
    have hbr : β r≠0 := by
      intro hz
      apply hb
      refine ⟨t,?_⟩
      intro z hzt
      rcases exhaust_three hsr hst hrt z with h|h|h
      · rwa [h]
      · rwa [h]
      · exact False.elim (hzt h)
    have hbt : β t≠0 := by
      intro hz
      apply hb
      refine ⟨r,?_⟩
      intro z hzr
      rcases exhaust_three hsr hst hrt z with h|h|h
      · rwa [h]
      · exact False.elim (hzr h)
      · rwa [h]
    have hat : α t=0 := by
      by_contra ht
      exact hrt (hOne r t (mul_ne_zero har hbr) (mul_ne_zero ht hbt))
    exact ⟨s,r,t,hsr,hst,hrt,has,har,hat,hbs,hbr,hbt⟩
  right
  right
  by_cases hbi : β i=0
  · exact produce hij hai haj hbi
  · have hbj : β j=0 := by
      by_contra hbj
      exact hij (hOne i j (mul_ne_zero hai hbi) (mul_ne_zero haj hbj))
    exact produce hij.symm haj hai hbj

variable {J : Type*} [Fintype J]
theorem RankOneFrame.serial_of_atMostOne (X : Matrix (Fin 3) J K)
    (Y : Matrix J (Fin 3) K) (α β : Fin 3→K) (H : RankOneFrame X Y α β)
    (hOne : ∀ i j, α i*β i≠0 → α j*β j≠0 → i=j) (h2 : (2:K)≠0) :
    SerialFlag X Y := by
  rcases rankOne_support_cases α β hOne with ⟨i,hi⟩|⟨i,hi⟩|⟨s,r,t,hsr,hst,hrt,ha,har,hat,hbs,hbr,hbt⟩
  · exact H.serial_of_pure_row i hi h2
  · exact H.serial_of_pure_column i hi h2
  · exact H.serial_of_opposite_extra s r t hsr hst hrt ha har hat hbs hbr hbt

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.rankOne_support_cases
