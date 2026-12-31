import SerialFour.CharThreeNoPureFinal
import SerialFour.TripleRows
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33NoRB2
import SerialFour.DenseO2Finish

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Every donor has a zero coordinate in each factor. For inactive
donors, a dense factor would force the opposite factor to be zero. -/
theorem minimum_all_no_dense [CharP K 3] (hMin : MinimumFailure A B) (d : J) :
    (∃ i,A i d=0)∧(∃i,B d i=0) := by
  by_cases ht : (B*A) d d=0
  · by_cases ha : ∃ i,A i d*B d i≠0
    · exact minimum_O_no_dense A B hMin d ht ha
    · push_neg at ha
      obtain ⟨i,hA⟩ := (minimum_bilateral A B hMin).1 d
      obtain ⟨j,hB⟩ := (minimum_bilateral A B hMin).2 d
      exact ⟨⟨j,(mul_eq_zero.mp (ha j)).resolve_right hB⟩,⟨i,(mul_eq_zero.mp (ha i)).resolve_left hA⟩⟩
  · exact minimum_nonzero_trace_no_dense A B hMin d ht

theorem triple012_impossible [CharP K 3] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hNo : ¬SerialFlag A B)
    (h3 : PairedTriple A B 0 1 2 g d p) (h4 : PairedFull A B g d p q) : False := by
  have hLocal := pairedTriple_no_localReach A B hNo (i:=0) (j:=1) (k:=2) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  obtain ⟨i,j,d',hd'⟩ := dense_local3_reach_two _ _ h3.1 h3.2
    (i:=0) (j:=1) (k:=2) (g:=0) (by decide) (by decide) (by decide)
    (by simpa [h.a0,h.b0,h.gamma_ne]) (by simpa [h.a1,h.b1,h.gamma_ne])
    (Or.inl (by simpa [h.a2]))
  exact hLocal i j 0 d' hd'

theorem triple013_impossible [CharP K 3] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hNo : ¬SerialFlag A B)
    (h3 : PairedTriple A B 0 1 3 g d p) (h4 : PairedFull A B g d p q) : False := by
  have hLocal := pairedTriple_no_localReach A B hNo (i:=0) (j:=1) (k:=3) (l:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  obtain ⟨i,j,d',hd'⟩ := dense_local3_reach_two _ _ h3.1 h3.2
    (i:=0) (j:=1) (k:=2) (g:=0) (by decide) (by decide) (by decide)
    (by simpa [h.a0,h.b0,h.gamma_ne]) (by simpa [h.a1,h.b1,h.gamma_ne])
    (Or.inr (by simpa [h.b3,h.gamma_ne]))
  exact hLocal i j 0 d' hd'

theorem pureR_local023 [CharP K 3] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hp : PureR A B p) (hNo : ¬SerialFlag A B)
    (h3 : PairedTriple A B 0 2 3 g d p) (h4 : PairedFull A B g d p q) :
    A 3 d≠0 ∧ A 2 d=A 0 d ∧ B d 3=B d 0 := by
  let C : Matrix (Fin 3) (Fin 3) K := A.submatrix ![0,2,3] ![g,d,p]
  let D : Matrix (Fin 3) (Fin 3) K := B.submatrix ![g,d,p] ![0,2,3]
  have hLocal := pairedTriple_no_localReach A B hNo (i:=0) (j:=2) (k:=3) (l:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  have h0 : C 0 0*D 0 0≠0 := by simp [C,D,h.a0,h.b0,h.gamma_ne]
  have hOpp := residualTriple_opposite C D h3.1 h3.2 h0 hLocal
  have hAr01 : residualTripleA C 0 1=A 2 p := by simp [residualTripleA,minorA3,C,h.a0,h.a2,hp.a0]
  have hAr00 : residualTripleA C 0 0=A 2 d-A 0 d := by simp [residualTripleA,minorA3,C,h.a0,h.a2]
  have hAr10 : residualTripleA C 1 0=A 3 d := by simp [residualTripleA,minorA3,C,h.a0,h.a3]
  have hBr01 : residualTripleB D 0 1=γ*(B d 3-B d 0) := by simp [residualTripleB,minorB3,D,h.b0,h.b3]; ring
  have hdOff : Off10 (residualTripleA C) (residualTripleB D) 0 := by
    rcases hOpp with hh|hh
    · exact False.elim (hp.a2 (hAr01.symm.trans hh.2.1))
    · exact hh.1
  exact ⟨by rw [←hAr10]; exact hdOff.2.1,sub_eq_zero.mp (hAr00.symm.trans hdOff.1),
    sub_eq_zero.mp ((mul_eq_zero.mp (hBr01.symm.trans hdOff.2.2.2)).resolve_left h.gamma_ne)⟩

theorem pureR_local123 [CharP K 3] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hp : PureR A B p) (hNo : ¬SerialFlag A B)
    (h3 : PairedTriple A B 1 2 3 g d p) (h4 : PairedFull A B g d p q) :
    A 3 d≠0 ∧ A 2 d=A 1 d ∧ B d 3= -B d 1 := by
  let C : Matrix (Fin 3) (Fin 3) K := A.submatrix ![1,2,3] ![g,d,p]
  let D : Matrix (Fin 3) (Fin 3) K := B.submatrix ![g,d,p] ![1,2,3]
  have hLocal := pairedTriple_no_localReach A B hNo (i:=1) (j:=2) (k:=3) (l:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  have h0 : C 0 0*D 0 0≠0 := by simp [C,D,h.a1,h.b1,h.gamma_ne]
  have hOpp := residualTriple_opposite C D h3.1 h3.2 h0 hLocal
  have hAr01 : residualTripleA C 0 1=A 2 p := by simp [residualTripleA,minorA3,C,h.a1,h.a2,hp.a1]
  have hAr00 : residualTripleA C 0 0=A 2 d-A 1 d := by simp [residualTripleA,minorA3,C,h.a1,h.a2]
  have hAr10 : residualTripleA C 1 0=A 3 d := by simp [residualTripleA,minorA3,C,h.a1,h.a3]
  have hBr01 : residualTripleB D 0 1=(-γ)*(B d 3+B d 1) := by simp [residualTripleB,minorB3,D,h.b1,h.b3]; ring
  have hdOff : Off10 (residualTripleA C) (residualTripleB D) 0 := by
    rcases hOpp with hh|hh
    · exact False.elim (hp.a2 (hAr01.symm.trans hh.2.1))
    · exact hh.1
  refine ⟨by rw [←hAr10]; exact hdOff.2.1,sub_eq_zero.mp (hAr00.symm.trans hdOff.1),?_⟩
  have he := (mul_eq_zero.mp (hBr01.symm.trans hdOff.2.2.2)).resolve_left (neg_ne_zero.mpr h.gamma_ne)
  linear_combination he

theorem pureR_L_cycle [CharP K 3] (hMin : MinimumFailure A B)
    {g d p : J} {γ : K} (h : Shape A B g γ) (hp : PureR A B p)
    (hd : IsL A d) (hW : W B d≠0) (hpR : IsR B p) :
    (∃ q,PairedFull A B g d p q) ∧
    A 3 d≠0 ∧ (Z B p≠0 → A 2 d=A 0 d ∧ Z B d=0) ∧
    (B p 3+B p 1≠0 → A 2 d=A 1 d ∧ B d 3= -B d 1) := by
  have hNo := minimum_noFlag A B hMin
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hCross : (B*A) d p≠0 := by simp [Matrix.mul_apply,Fin.sum_univ_four,hp.a0,hp.a1,hp.a3,hp.a2,W] at hW ⊢; exact hW
  have ht := L_R_cycle A B h hgPair hd hpR hCross
  obtain ⟨q,h4⟩ := tripleEndpoint_exists A B hMin.1 ht
  have ha3 : A 3 d≠0 := by
    rcases tripleTerm_has_paired_rows A B ht with hh|hh|hh|hh
    · exact False.elim (triple012_impossible A B h hNo hh h4)
    · exact False.elim (triple013_impossible A B h hNo hh h4)
    · exact (pureR_local023 A B h hp hNo hh h4).1
    · exact (pureR_local123 A B h hp hNo hh h4).1
  refine ⟨⟨q,h4⟩,ha3,?_,?_⟩
  · intro hz
    have ha : (A.submatrix (![0,2,3]:Fin 3→Fin 4) ![g,d,p]).det = -(A 3 d*A 2 p) := by
      rw [Matrix.det_fin_three]
      simp [h.a0,h.a2,h.a3,hp.a0,hp.a1,hp.a3]
      ring
    have hb : (B.submatrix (![g,d,p]:Fin 3→J) ![0,2,3]).det=γ*W B d*Z B p := by
      rw [Matrix.det_fin_three]
      simp [h.b0,h.b2,h.b3,hp.b2,W,Z]
      ring
    have hh := pureR_local023 A B h hp hNo
      ⟨ha.symm ▸ neg_ne_zero.mpr (mul_ne_zero ha3 hp.a2),hb.symm ▸ mul_ne_zero (mul_ne_zero h.gamma_ne hW) hz⟩ h4
    exact ⟨hh.2.1,by unfold Z; rw [hh.2.2,sub_self]⟩
  · intro hz
    have ha : (A.submatrix (![1,2,3]:Fin 3→Fin 4) ![g,d,p]).det= -(A 3 d*A 2 p) := by
      rw [Matrix.det_fin_three]
      simp [h.a1,h.a2,h.a3,hp.a0,hp.a1,hp.a3]
      ring
    have hb : (B.submatrix (![g,d,p]:Fin 3→J) ![1,2,3]).det= -γ*W B d*(B p 3+B p 1) := by
      rw [Matrix.det_fin_three]
      simp [h.b1,h.b2,h.b3,hp.b2,W]
      ring
    have hh := pureR_local123 A B h hp hNo
      ⟨ha.symm ▸ neg_ne_zero.mpr (mul_ne_zero ha3 hp.a2),hb.symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.gamma_ne) hW) hz⟩ h4
    exact hh.2

#print axioms pureR_L_cycle

end SerialFour.Source33
