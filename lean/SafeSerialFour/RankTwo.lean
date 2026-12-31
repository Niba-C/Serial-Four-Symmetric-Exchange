import SafeSerialFour.Core

namespace SafeSerialFour
noncomputable section

variable {K J : Type*} [Field K]

def detA2 (A : Matrix (Fin 2) J K) (g h : J) : K :=
  A 0 g * A 1 h - A 0 h * A 1 g

def detB2 (B : Matrix J (Fin 2) K) (g h : J) : K :=
  B g 0 * B h 1 - B g 1 * B h 0

def Compatible2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (g h : J) : Prop :=
  detA2 A g h ≠ 0 ∧ detB2 B g h ≠ 0

/-- A compatible residual pair with an actual active first pivot. -/
def Serial2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) : Prop :=
  ∃ g h, Compatible2 A B g h ∧ IsActive A B g

def Pure2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (d : J) : Prop :=
  (A 0 d = 0 ∨ A 1 d = 0) ∧ (B d 0 = 0 ∨ B d 1 = 0)

def Off01 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (d : J) : Prop :=
  A 0 d ≠ 0 ∧ A 1 d = 0 ∧ B d 0 = 0 ∧ B d 1 ≠ 0

def Off10 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (d : J) : Prop :=
  A 0 d = 0 ∧ A 1 d ≠ 0 ∧ B d 0 ≠ 0 ∧ B d 1 = 0

def Diag00 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (d : J) : Prop :=
  A 0 d ≠ 0 ∧ A 1 d = 0 ∧ B d 0 ≠ 0 ∧ B d 1 = 0

def Diag11 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (d : J) : Prop :=
  A 0 d = 0 ∧ A 1 d ≠ 0 ∧ B d 0 = 0 ∧ B d 1 ≠ 0

variable {A : Matrix (Fin 2) J K} {B : Matrix J (Fin 2) K} {g h d : J}

theorem compatible2_symm (hc : Compatible2 A B g h) : Compatible2 A B h g := by
  constructor
  · have he : detA2 A h g = -detA2 A g h := by unfold detA2; ring
    rw [he]
    exact neg_ne_zero.mpr hc.1
  · have he : detB2 B h g = -detB2 B g h := by unfold detB2; ring
    rw [he]
    exact neg_ne_zero.mpr hc.2

theorem compatible2_ne (hc : Compatible2 A B g h) : g ≠ h := by
  intro hh
  subst h
  exact hc.1 (by simp [detA2])

theorem compatible2_bilateral_left (hc : Compatible2 A B g h) : IsBilateral A B g := by
  constructor
  · by_contra hn
    push_neg at hn
    exact hc.1 (by simp [detA2, hn])
  · by_contra hn
    push_neg at hn
    exact hc.2 (by simp [detB2, hn])

theorem inactive2_offdiag (hb : IsBilateral A B d) (hn : ¬IsActive A B d) :
    Off01 A B d ∨ Off10 A B d := by
  have hzB (i : Fin 2) (hi : A i d ≠ 0) : B d i = 0 := by
    by_contra hh
    exact hn ⟨i, hi, hh⟩
  have hzA (i : Fin 2) (hi : B d i ≠ 0) : A i d = 0 := by
    by_contra hh
    exact hn ⟨i, hh, hi⟩
  obtain ⟨⟨i, hi⟩,j,hj⟩ := hb
  fin_cases i <;> fin_cases j
  · exact False.elim (hj (hzB 0 hi))
  · exact Or.inl ⟨hi, hzA 1 hj, hzB 0 hi, hj⟩
  · exact Or.inr ⟨hzA 0 hj, hi, hj, hzB 1 hi⟩
  · exact False.elim (hj (hzB 1 hi))

theorem offdiag_pair_of_noSerial2 (hn : ¬Serial2 A B) (hc : Compatible2 A B g h) :
    ∃ x y, Off01 A B x ∧ Off10 A B y := by
  have hg : ¬IsActive A B g := fun ha => hn ⟨g,h,hc,ha⟩
  have hh : ¬IsActive A B h := fun ha => hn ⟨h,g,compatible2_symm hc,ha⟩
  rcases inactive2_offdiag (compatible2_bilateral_left hc) hg with H1 | H1
  · rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hc)) hh with H2 | H2
    · exact False.elim (hc.1 (by simp [detA2, H1.2.1, H2.2.1]))
    · exact ⟨g,h,H1,H2⟩
  · rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hc)) hh with H2 | H2
    · exact ⟨h,g,H2,H1⟩
    · exact False.elim (hc.1 (by simp [detA2, H1.1, H2.1]))

theorem active2_diag_of_noSerial2 (hn : ¬Serial2 A B)
    (hg : Off01 A B g) (hh : Off10 A B h) (hd : IsActive A B d) :
    Diag00 A B d ∨ Diag11 A B d := by
  obtain ⟨i, ha, hb⟩ := hd
  fin_cases i
  · have ha1 : A 1 d = 0 := by
      by_contra hne
      apply hn
      refine ⟨d,g,⟨?_,?_⟩,⟨0,ha,hb⟩⟩
      · simp [detA2, hg.2.1, mul_ne_zero hg.1 hne]
      · simp [detB2, hg.2.2.1]
        exact ⟨hb, hg.2.2.2⟩
    have hb1 : B d 1 = 0 := by
      by_contra hne
      apply hn
      refine ⟨d,h,⟨?_,?_⟩,⟨0,ha,hb⟩⟩
      · simp [detA2, hh.1]
        exact ⟨ha, hh.2.1⟩
      · simp [detB2, hh.2.2.2, mul_ne_zero hne hh.2.2.1]
    exact Or.inl ⟨ha,ha1,hb,hb1⟩
  · have ha0 : A 0 d = 0 := by
      by_contra hne
      apply hn
      refine ⟨d,h,⟨?_,?_⟩,⟨1,ha,hb⟩⟩
      · simp [detA2, hh.1, mul_ne_zero hne hh.2.1]
      · simp [detB2, hh.2.2.2]
        exact ⟨hb, hh.2.2.1⟩
    have hb0 : B d 0 = 0 := by
      by_contra hne
      apply hn
      refine ⟨d,g,⟨?_,?_⟩,⟨1,ha,hb⟩⟩
      · simp [detA2, hg.2.1]
        exact ⟨hg.1, ha⟩
      · simp [detB2, hg.2.2.1, mul_ne_zero hne hg.2.2.2]
    exact Or.inr ⟨ha0,ha,hb0,hb⟩

theorem pure2_of_noSerial2 (hn : ¬Serial2 A B)
    (hc : ∃ g h, Compatible2 A B g h) (hd : IsBilateral A B d) : Pure2 A B d := by
  obtain ⟨g,h,hc⟩ := hc
  obtain ⟨x,y,hx,hy⟩ := offdiag_pair_of_noSerial2 hn hc
  by_cases ha : IsActive A B d
  · rcases active2_diag_of_noSerial2 hn hx hy ha with H | H
    · exact ⟨Or.inr H.2.1, Or.inr H.2.2.2⟩
    · exact ⟨Or.inl H.1, Or.inl H.2.2.1⟩
  · rcases inactive2_offdiag hd ha with H | H
    · exact ⟨Or.inr H.2.1, Or.inl H.2.2.1⟩
    · exact ⟨Or.inl H.1, Or.inr H.2.2.2⟩

variable [Fintype J]

theorem compatible2_of_det_mul_ne_zero (hdet : (A * B).det ≠ 0) :
    ∃ g h, Compatible2 A B g h := by
  obtain ⟨f,hA,hB⟩ := MatroidGap.common_minor_of_det_mul_ne_zero A B hdet
  refine ⟨f 0,f 1,?_⟩
  constructor
  · simpa [Matrix.det_fin_two, detA2] using hA
  · simpa [Matrix.det_fin_two, detB2] using hB

theorem active2_of_diag_ne_zero (i : Fin 2) (hdiag : (A * B) i i ≠ 0) :
    ∃ d, A i d ≠ 0 ∧ B d i ≠ 0 := by
  classical
  by_contra hn
  apply hdiag
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro d _
  by_contra hprod
  exact hn ⟨d, (mul_ne_zero_iff.mp hprod).1, (mul_ne_zero_iff.mp hprod).2⟩

theorem diagonal_zero_of_noSerial2 (hn : ¬Serial2 A B)
    (hdet : (A * B).det ≠ 0) : (A * B) 0 0 = 0 ∨ (A * B) 1 1 = 0 := by
  by_contra hboth
  push_neg at hboth
  obtain ⟨g,h,hc⟩ := compatible2_of_det_mul_ne_zero hdet
  obtain ⟨x,y,hx,hy⟩ := offdiag_pair_of_noSerial2 hn hc
  obtain ⟨d,hdA,hdB⟩ := active2_of_diag_ne_zero 0 hboth.1
  obtain ⟨e,heA,heB⟩ := active2_of_diag_ne_zero 1 hboth.2
  have hd : Diag00 A B d := by
    rcases active2_diag_of_noSerial2 hn hx hy ⟨0,hdA,hdB⟩ with H | H
    · exact H
    · exact False.elim (hdA H.1)
  have he : Diag11 A B e := by
    rcases active2_diag_of_noSerial2 hn hx hy ⟨1,heA,heB⟩ with H | H
    · exact False.elim (heA H.2.1)
    · exact H
  apply hn
  refine ⟨d,e,⟨?_,?_⟩,⟨0,hdA,hdB⟩⟩
  · simp [detA2, hd.2.1, he.1, mul_ne_zero hdA heA]
  · simp [detB2, hd.2.2.2, he.2.2.1, mul_ne_zero hdB heB]

theorem serial2_of_det_mul_diag (hdet : (A * B).det ≠ 0)
    (h0 : (A * B) 0 0 ≠ 0) (h1 : (A * B) 1 1 ≠ 0) : Serial2 A B := by
  by_contra hn
  exact (diagonal_zero_of_noSerial2 hn hdet).elim h0 h1

end
end SafeSerialFour

#print axioms SafeSerialFour.pure2_of_noSerial2
#print axioms SafeSerialFour.diagonal_zero_of_noSerial2
#print axioms SafeSerialFour.serial2_of_det_mul_diag
