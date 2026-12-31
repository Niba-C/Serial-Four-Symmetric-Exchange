import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source32Cycle

namespace SerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- If there exists any nonzero three-cycle through the source, then all
three shared geometric properties follow from its actual full-endpoint
classification. All reconstructing R donors have A3=0, every L donor has
B2=0, and an L donor with B3≠0 has A3=0. -/
theorem properties_of_cycle [CharP K 3] {g : J} {γ : K}
    (h : Shape A B g γ) (hAB : A*B=1) (hNo : ¬SerialFlag A B)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (a b : J) (ha : IsL A a) (hb : IsR B b) (hab : (B*A) a b ≠ 0) :
    SourceProperties A B := by
  have hc := classify_cycle A B h hAB hNo hPair hSource ha hb hab
  have aX := (L_R_disjoint A B h hPair a).resolve_left ha
  have aW : W B a = 0 := hc.L_B2_zero
  have aZ : Z B a ≠ 0 := hc.L_B3_ne
  have bV : v A b ≠ 0 := hc.R_A3_ne
  have hRec (q : J) (hq : Reconstruct A B q) : A 3 q = 0 := by
    by_contra hn
    have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1,hq.b2]
    have hqy := (L_R_disjoint A B h hPair q).resolve_right hqR
    have hcross : (B*A) a q ≠ 0 := by
      rw [adapted_gram A B,aX,aW,hqy]
      simp [v,hn,aZ]
    exact hq.a0 (classify_cycle A B h hAB hNo hPair hSource ha hqR hcross).R_A0_zero
  obtain ⟨q,hq⟩ := reconstruct_exists A B h hAB hPair hSource
  have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1,hq.b2]
  have hqy := (L_R_disjoint A B h hPair q).resolve_right hqR
  have hqv : v A q = 0 := hRec q hq
  have hqu : u A q ≠ 0 := by
    simp [u,hq.a1,hq.a2,hq.a0]
  have hW (d : J) (hd : IsL A d) : B d 2 = 0 := by
    by_contra hn
    have hdX := (L_R_disjoint A B h hPair d).resolve_left hd
    have hcross : (B*A) d q ≠ 0 := by
      rw [adapted_gram A B,hdX,hqy,hqv]
      simp [W,hn,hqu]
    exact hq.a0 (classify_cycle A B h hAB hNo hPair hSource hd hqR hcross).R_A0_zero
  refine ⟨hRec,hW,?_⟩
  intro d hd hz
  have hdX := (L_R_disjoint A B h hPair d).resolve_left hd
  have hdW : W B d = 0 := hW d hd
  have hby := (L_R_disjoint A B h hPair b).resolve_right hb
  have hcross : (B*A) d b ≠ 0 := by
    rw [adapted_gram A B,hdX,hdW,hby]
    simp [Z,hz,bV]
  exact (classify_cycle A B h hAB hNo hPair hSource hd hb hcross).L_A3_zero

#print axioms properties_of_cycle

end SerialFour.Source32
