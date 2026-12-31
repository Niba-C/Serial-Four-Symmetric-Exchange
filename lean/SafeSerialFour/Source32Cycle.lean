import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source32Coordinates
import SafeSerialFour.TripleRows
import SafeSerialFour.TripleResidual

open Matrix
namespace SafeSerialFour.Source32

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Nonzero cyclic principal determinant from an L→R cross-pairing. -/
theorem L_R_cycle {g d p : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ q, pairTerm (B*A) g q = 0)
    (hd : IsL A d) (hp : IsR B p) (hc : (B*A) d p ≠ 0) :
    tripleTerm (B*A) g d p ≠ 0 := by
  have hXd := (L_R_disjoint A B h hPair d).resolve_left hd
  have hyp := (L_R_disjoint A B h hPair p).resolve_right hp
  unfold tripleTerm
  rw [shape_trace A B h,forward_cross A B h d,backward_cross A B h d,
    forward_cross A B h p,backward_cross A B h p,hXd,hyp]
  simp
  exact ⟨⟨⟨h.gamma_ne,hd⟩,hc⟩,hp⟩

structure CycleShape (d p : J) : Prop where
  L_A3_zero : A 3 d = 0
  L_B2_zero : B d 2 = 0
  L_B3_ne : B d 3 ≠ 0
  R_A0_zero : A 0 p = 0
  R_A1_zero : A 1 p = 0
  R_A3_ne : A 3 p ≠ 0
  R_B3_zero : B p 3 = 0

/-- The dense-two local row triple 0,1,2 cannot be paired inside an actual
full endpoint containing g. -/
theorem triple012_impossible [SafeCharFour K] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hNo : ¬ SerialFlag A B)
    (h3 : PairedTriple A B 0 1 2 g d p) (h4 : PairedFull A B g d p q) : False := by
  have hLocal := pairedTriple_no_localReach A B hNo (i:=0) (j:=1) (k:=2) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  obtain ⟨i,j,d',hd'⟩ := dense_local3_reach_two _ _ h3.1 h3.2
    (i:=0) (j:=1) (k:=2) (g:=0) (by decide) (by decide) (by decide)
    (by simpa [h.a0,h.b0,h.gamma_ne])
    (by simpa [h.a1,h.b1,h.gamma_ne])
    (Or.inl (by simpa [h.a2]))
  exact hLocal i j 0 d' hd'

/-- Feasible row triple 0,1,3: the known L difference fixes the first
residual orientation. R inactivity makes its two original S coordinates
zero directly, without any sign assumptions. -/
theorem classify_triple013 [SafeCharFour K] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hNo : ¬SerialFlag A B)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hd : IsL A d) (hp : IsR B p)
    (h3 : PairedTriple A B 0 1 3 g d p) (h4 : PairedFull A B g d p q) :
    CycleShape A B d p := by
  let C : Matrix (Fin 3) (Fin 3) K := A.submatrix ![0,1,3] ![g,d,p]
  let D : Matrix (Fin 3) (Fin 3) K := B.submatrix ![g,d,p] ![0,1,3]
  have hLocal := pairedTriple_no_localReach A B hNo (i:=0) (j:=1) (k:=3) (l:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  have h0 : C 0 0 * D 0 0 ≠ 0 := by simp [C,D,h.a0,h.b0,h.gamma_ne]
  have hOpp := residualTriple_opposite C D h3.1 h3.2 h0 hLocal
  have hAr00 : residualTripleA C 0 0 = A 1 d - A 0 d := by
    simp [residualTripleA,minorA3,C,h.a0,h.a1]
  have hAr10 : residualTripleA C 1 0 = A 3 d := by
    simp [residualTripleA,minorA3,C,h.a0,h.a3]
  have hAr11 : residualTripleA C 1 1 = A 3 p := by
    simp [residualTripleA,minorA3,C,h.a0,h.a3]
  have hBr00 : residualTripleB D 0 0 = γ * (B d 0 + B d 1) := by
    simp [residualTripleB,minorB3,D,h.b0,h.b1]
    ring
  have hBr01 : residualTripleB D 0 1 = γ * B d 3 := by
    simp [residualTripleB,minorB3,D,h.b0,h.b3]
  have hBr10 : residualTripleB D 1 0 = γ * (B p 0 + B p 1) := by
    simp [residualTripleB,minorB3,D,h.b0,h.b1]
    ring
  have hBr11 : residualTripleB D 1 1 = γ * B p 3 := by
    simp [residualTripleB,minorB3,D,h.b0,h.b3]
  have hArne : residualTripleA C 0 0 ≠ 0 := by
    rw [hAr00]
    intro hz
    apply hd
    unfold y
    linear_combination -hz
  obtain ⟨hd0,hp0⟩ : Off01 (residualTripleA C) (residualTripleB D) 0 ∧
      Off10 (residualTripleA C) (residualTripleB D) 1 := by
    rcases hOpp with h | h
    · exact h
    · exact False.elim (hArne h.1.1)
  have hA3d := hAr10.symm.trans hd0.2.1
  have hB03 : γ * (B d 0 + B d 1) = 0 := hBr00.symm.trans hd0.2.2.1
  have hBsum := (mul_eq_zero.mp hB03).resolve_left h.gamma_ne
  have hdX := (L_R_disjoint A B h hPair d).resolve_left hd
  have hB2d : B d 2 = 0 := by
    unfold X at hdX
    linear_combination hdX-hBsum
  have hB3d : B d 3 ≠ 0 := by
    have hh := hd0.2.2.2
    rw [hBr01] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hpA3 : A 3 p ≠ 0 := by rw [← hAr11]; exact hp0.2.1
  have hpBsum : B p 0 + B p 1 ≠ 0 := by
    have hh := hp0.2.2.1
    rw [hBr10] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hpB3 : B p 3 = 0 := (mul_eq_zero.mp
    (hBr11.symm.trans hp0.2.2.2)).resolve_left h.gamma_ne
  have hpEq : A 1 p = A 0 p := (sub_eq_zero.mp
    ((L_R_disjoint A B h hPair p).resolve_right hp)).symm
  have hpI := R_inactive A B h hSource hp
  have hpA0 : A 0 p = 0 := by
    by_contra hn
    have hb0 := (mul_eq_zero.mp (hpI 0)).resolve_left hn
    have hb1 := (mul_eq_zero.mp (hpI 1)).resolve_left (by rwa [hpEq])
    exact hpBsum (by rw [hb0,hb1,add_zero])
  exact ⟨hA3d,hB2d,hB3d,hpA0,hpEq.trans hpA0,hpA3,hpB3⟩

/-- Feasible local triple i,2,3 where i is either active S row. The
opposite residual orientation would create the impossible dense triple
0,1,2. -/
theorem classify_triple_i23 [SafeCharFour K] {g d p q : J} {γ : K}
    (h : Shape A B g γ) (hNo : ¬SerialFlag A B)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hd : IsL A d) (hp : IsR B p)
    (i l : Fin 4) (hi2 : i≠2) (hi3 : i≠3) (hil : i≠l) (h2l : (2:Fin 4)≠l) (h3l : (3:Fin 4)≠l)
    (hiA : A i g = 1) (hiB : B g i ≠ 0) (hip : A i p = A 0 p)
    (h3 : PairedTriple A B i 2 3 g d p) (h4 : PairedFull A B g d p q) :
    CycleShape A B d p := by
  let C : Matrix (Fin 3) (Fin 3) K := A.submatrix ![i,2,3] ![g,d,p]
  let D : Matrix (Fin 3) (Fin 3) K := B.submatrix ![g,d,p] ![i,2,3]
  have hLocal := pairedTriple_no_localReach A B hNo hi2 hi3 hil (by decide) h2l h3l h3 h4
  have h0 : C 0 0 * D 0 0 ≠ 0 := by simp [C,D,hiA,hiB]
  have hOpp := residualTriple_opposite C D h3.1 h3.2 h0 hLocal
  have hAr10 : residualTripleA C 1 0 = A 3 d := by
    simp [residualTripleA,minorA3,C,hiA,h.a3]
  have hAr01 : residualTripleA C 0 1 = A 2 p - A i p := by
    simp [residualTripleA,minorA3,C,hiA,h.a2]
  have hAr11 : residualTripleA C 1 1 = A 3 p := by
    simp [residualTripleA,minorA3,C,hiA,h.a3]
  have hBr00 : residualTripleB D 0 0 = B g i * B d 2 := by
    simp [residualTripleB,minorB3,D,h.b2]
  have hBr01 : residualTripleB D 0 1 = B g i * B d 3 := by
    simp [residualTripleB,minorB3,D,h.b3]
  have hBr10 : residualTripleB D 1 0 = B g i * B p 2 := by
    simp [residualTripleB,minorB3,D,h.b2]
  have hBr11 : residualTripleB D 1 1 = B g i * B p 3 := by
    simp [residualTripleB,minorB3,D,h.b3]
  have hpEq : A 1 p = A 0 p := (sub_eq_zero.mp
    ((L_R_disjoint A B h hPair p).resolve_right hp)).symm
  have hpI := R_inactive A B h hSource hp
  rcases hOpp with ⟨hd0,hp0⟩ | ⟨hd0,hp0⟩
  · have hA3d := hAr10.symm.trans hd0.2.1
    have hB2d := (mul_eq_zero.mp (hBr00.symm.trans hd0.2.2.1)).resolve_left hiB
    have hB3d : B d 3 ≠ 0 := by
      have hh := hd0.2.2.2
      rw [hBr01] at hh
      exact (mul_ne_zero_iff.mp hh).2
    have hpA3 : A 3 p ≠ 0 := by rw [← hAr11]; exact hp0.2.1
    have hpB2 : B p 2 ≠ 0 := by
      have hh := hp0.2.2.1
      rw [hBr10] at hh
      exact (mul_ne_zero_iff.mp hh).2
    have hpB3 := (mul_eq_zero.mp (hBr11.symm.trans hp0.2.2.2)).resolve_left hiB
    have hpA2 := (mul_eq_zero.mp (hpI 2)).resolve_right hpB2
    have he := sub_eq_zero.mp (hAr01.symm.trans hp0.1)
    rw [hpA2,hip] at he
    exact ⟨hA3d,hB2d,hB3d,he.symm,hpEq.trans he.symm,hpA3,hpB3⟩
  · have hB2d : B d 2 ≠ 0 := by
      have hh := hd0.2.2.1
      rw [hBr00] at hh
      exact (mul_ne_zero_iff.mp hh).2
    have hpA2ne : A 2 p - A 0 p ≠ 0 := by
      have hh := hp0.1
      rw [hAr01,hip] at hh
      exact hh
    have hpB2 := (mul_eq_zero.mp (hBr10.symm.trans hp0.2.2.1)).resolve_left hiB
    have hpBsum : B p 0 + B p 1 ≠ 0 := by simpa [IsR,X,hpB2] using hp
    have hdDiff : A 1 d - A 0 d ≠ 0 := by
      intro he
      exact hd (by unfold y; linear_combination -he)
    have hA012 : (A.submatrix (![0,1,2] : Fin 3 → Fin 4) ![g,d,p]).det =
        (A 1 d - A 0 d) * (A 2 p - A 0 p) := by
      rw [Matrix.det_fin_three]
      simp [h.a0,h.a1,h.a2,hpEq]
      ring
    have hB012 : (B.submatrix (![g,d,p] : Fin 3 → J) ![0,1,2]).det =
        -(γ * B d 2 * (B p 0 + B p 1)) := by
      rw [Matrix.det_fin_three]
      simp [h.b0,h.b1,h.b2,hpB2]
      ring
    exact False.elim (triple012_impossible A B h hNo
      ⟨hA012.symm ▸ mul_ne_zero hdDiff hpA2ne,
        hB012.symm ▸ neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.gamma_ne hB2d) hpBsum)⟩ h4)

/-- Complete classification of a nonzero principal3 cycle through the
A3/B2 source. The row triple is actual (by Cauchy-Binet), and every
possible ordered triple is covered. -/
theorem classify_cycle [SafeCharFour K] {g d p : J} {γ : K}
    (h : Shape A B g γ) (hAB : A*B=1) (hNo : ¬SerialFlag A B)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hd : IsL A d) (hp : IsR B p) (hc : (B*A) d p ≠ 0) :
    CycleShape A B d p := by
  have ht := L_R_cycle A B h hPair hd hp hc
  obtain ⟨q,h4⟩ := tripleEndpoint_exists A B hAB ht
  rcases tripleTerm_has_paired_rows A B ht with h3|h3|h3|h3
  · exact False.elim (triple012_impossible A B h hNo h3 h4)
  · exact classify_triple013 A B h hNo hPair hSource hd hp h3 h4
  · exact classify_triple_i23 A B h hNo hPair hSource hd hp 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide)
      h.a0 (by rw [h.b0]; exact h.gamma_ne) rfl h3 h4
  · apply classify_triple_i23 A B h hNo hPair hSource hd hp 1 0 <;> try decide
    · exact h.a1
    · rw [h.b1]; exact neg_ne_zero.mpr h.gamma_ne
    · exact (sub_eq_zero.mp ((L_R_disjoint A B h hPair p).resolve_right hp)).symm
    · exact h3
    · exact h4

#print axioms triple012_impossible
#print axioms classify_triple013
#print axioms classify_triple_i23
#print axioms classify_cycle

end SafeSerialFour.Source32
