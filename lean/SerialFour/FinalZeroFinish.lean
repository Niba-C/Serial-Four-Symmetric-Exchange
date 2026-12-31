import SerialFour.CharThreeScalar
import SerialFour.FinalZeroPartner
import SerialFour.DetFour

open Matrix
namespace SerialFour.FinalRanks
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem zero_tableau1 [CharP K 3] {g d0 d1 d : J}
    (hg : ZC0 A B g) (h0 : ZD0 A B d0) (h1 : ZD1 A B d1) (hd : ZPartner A B d)
    (hn : A 0 d≠A 2 d) : SerialFlag A B := by
  have hPair : (framePair A B g d0).pairWeight 0 1≠0 := by
    simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,hg.a1,hg.b1,hg.a0,
      h0.a0,h0.a1,h0.b0,h0.b1]
  have hA3 : (A.submatrix (![0,1,2]:Fin 3→Fin 4) ![g,d0,d1]).det =
      -(A 0 g*A 1 d0*A 1 d1) := by
    rw [Matrix.det_fin_three]
    simp [hg.a1,hg.a2,h0.a0,h0.a2,h1.a0,h1.a2] <;> ring
  have hB3 : (B.submatrix (![g,d0,d1]:Fin 3→J) ![0,1,2]).det =
      B g 1*B d0 0*B d1 0 := by
    rw [Matrix.det_fin_three]
    simp [hg.b2,h0.b1,h0.b2,h1.b1,h1.b2] <;> ring
  have hA4 : (A.submatrix id (![g,d0,d1,d]:Fin 4→J)).det =
      A 0 g*A 1 d0*A 1 d1*(A 0 d-A 2 d) := by
    rw [det_four]
    simp [hg.a1,hg.a2,hg.a3,h0.a0,h0.a2,h0.a3,h1.a0,h1.a2,h1.a3,hd.a3]
    ring
  have hB4 : (B.submatrix (![g,d0,d1,d]:Fin 4→J) id).det =
      B g 1*B d0 0*B d1 0*B d 3 := by
    rw [det_four]
    simp [hg.b2,hg.b3,h0.b1,h0.b2,h0.b3,h1.b1,h1.b2,h1.b3,hd.b0,hd.b1,hd.b2]
    ring
  have hAprod := mul_ne_zero (mul_ne_zero hg.a0 h0.a1) h1.a1
  have hBprod := mul_ne_zero (mul_ne_zero hg.b1 h0.b0) h1.b0
  exact serialFlag_of_chain4 (A:=A) (B:=B) (i:=0) (j:=1) (k:=2) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg.center.1 hPair
    ⟨hA3.symm ▸ neg_ne_zero.mpr hAprod,hB3.symm ▸ hBprod⟩
    ⟨hA4.symm ▸ mul_ne_zero hAprod (sub_ne_zero.mpr hn),hB4.symm ▸ mul_ne_zero hBprod hd.b3⟩

theorem zero_tableau2 [CharP K 3] {g d0 d2 d : J}
    (hg : ZC0 A B g) (h0 : ZD0 A B d0) (h2 : ZD2 A B d2) (hd : ZPartner A B d)
    (hn : A 0 d≠A 1 d) : SerialFlag A B := by
  have hPair : (framePair A B g d0).pairWeight 0 2≠0 := by
    simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,hg.a2,hg.b2,hg.b1,hg.a0,
      h0.a0,h0.a2,h0.a1,h0.b0,h0.b2]
  have hA3 : (A.submatrix (![0,2,1]:Fin 3→Fin 4) ![g,d0,d2]).det =
      -(A 0 g*A 1 d0*A 2 d2) := by
    rw [Matrix.det_fin_three]
    simp [hg.a1,hg.a2,h0.a0,h0.a2,h2.a0,h2.a1] <;> ring
  have hB3 : (B.submatrix (![g,d0,d2]:Fin 3→J) ![0,2,1]).det =
      -(B g 1*B d0 0*B d2 0) := by
    rw [Matrix.det_fin_three]
    simp [hg.b2,h0.b1,h0.b2,h2.b1,h2.b2] <;> ring
  have hA4 : (A.submatrix (![0,2,1,3]:Fin 4→Fin 4) (![g,d0,d2,d]:Fin 4→J)).det =
      A 0 g*A 1 d0*A 2 d2*(A 0 d-A 1 d) := by
    rw [det_four]
    simp [hg.a1,hg.a2,hg.a3,h0.a0,h0.a2,h0.a3,h2.a0,h2.a1,h2.a3,hd.a3]
    ring
  have hB4 : (B.submatrix (![g,d0,d2,d]:Fin 4→J) (![0,2,1,3]:Fin 4→Fin 4)).det =
      -(B g 1*B d0 0*B d2 0*B d 3) := by
    rw [det_four]
    simp [hg.b2,hg.b3,h0.b1,h0.b2,h0.b3,h2.b1,h2.b2,h2.b3,hd.b0,hd.b1,hd.b2]
    ring
  have hAprod := mul_ne_zero (mul_ne_zero hg.a0 h0.a1) h2.a2
  have hBprod := mul_ne_zero (mul_ne_zero hg.b1 h0.b0) h2.b0
  have h4 : PairedFull A B g d0 d2 d :=
    (pairedFull_iff_ordered A B (r:=0) (s:=2) (k:=1) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g d0 d2 d).mpr
      ⟨hA4.symm ▸ mul_ne_zero hAprod (sub_ne_zero.mpr hn),hB4.symm ▸ neg_ne_zero.mpr (mul_ne_zero hBprod hd.b3)⟩
  exact serialFlag_of_chain4 (A:=A) (B:=B) (i:=0) (j:=2) (k:=1) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hg.center.1 hPair
    ⟨hA3.symm ▸ neg_ne_zero.mpr hAprod,hB3.symm ▸ neg_ne_zero.mpr hBprod⟩ h4

/-- Complete literal contradiction of the radical-zero normalized shape.
The two explicit ordered tableaux are checked via actual minors. -/
theorem zero_model_impossible [CharP K 3] (hMin : MinimumFailure A B)
    (hPartner : ∀ g : J,(B*A) g g≠0→∃ d : J,pairTerm (B*A) g d≠0)
    (Z : ZeroModel A B) : False := by
  obtain ⟨g0,hg0⟩ := centered_exists A B hMin.1 Z.N1 0
  obtain ⟨g1,hg1⟩ := centered_exists A B hMin.1 Z.N1 1
  obtain ⟨g2,hg2⟩ := centered_exists A B hMin.1 Z.N1 2
  obtain ⟨g3,hg3⟩ := centered_exists A B hMin.1 Z.N1 3
  have h0 := zero_center0 A B hMin Z hg0
  have h1 := zero_center1 A B Z hg1
  have h2 := zero_center2 A B Z hg2
  have h3 := zero_center3 A B Z hg3
  obtain ⟨⟨d0,hd0⟩,⟨d1,hd1⟩,⟨d2,hd2⟩⟩ := zero_model_directions A B hMin Z h0 h1 h2 h3
  obtain ⟨d,hd⟩ := zero_partner_exists A B hMin hPartner h0 h1 h2 h3
  apply minimum_noFlag A B hMin
  by_cases he : A 0 d=A 2 d
  · exact zero_tableau2 A B h0 hd0 hd2 hd (fun hh=>hd.diff (hh.symm.trans he))
  · exact zero_tableau1 A B h0 hd0 hd1 hd he

theorem minimum_radical_dense [CharP K 3] (hMin : MinimumFailure A B)
    (hPartner : ∀ g : J,(B*A) g g≠0→∃ d : J,pairTerm (B*A) g d≠0)
    (hN1 : N1Frame A B)
    (R : RadicalPlane A B) : ∀ i,R.P.u i≠0 := by
  intro r hr
  obtain ⟨i,j,k,hGeom⟩ := radical_zero_geometry A B hMin hN1 R r hr
  obtain ⟨e,w,hw,Z⟩ := zero_model_of_radical_zero A B hMin hN1 R r i j k hGeom
  have hPartner' : ∀ g : J,(chartB B e w*chartA A e w) g g≠0→
      ∃ d : J,pairTerm (chartB B e w*chartA A e w) g d≠0 := by
    rw [chart_gram A B e w hw]
    exact hPartner
  exact zero_model_impossible (chartA A e w) (chartB B e w)
    (chart_minimum A B hMin e w hw) hPartner' Z

#print axioms zero_model_impossible
#print axioms minimum_radical_dense
end SerialFour.FinalRanks
