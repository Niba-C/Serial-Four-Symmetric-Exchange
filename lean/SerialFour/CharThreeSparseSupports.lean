import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic

namespace SerialFour

private theorem card_two_inter_one {P Q : Finset (Fin 4)}
    (hP : P.card=2) (hQ : Q.card=2) (hne : P≠Q)
    (hpos : 0<(P∩Q).card) : (P∩Q).card=1 := by
  have hle := Finset.card_le_card (Finset.inter_subset_left : P∩Q⊆P)
  by_contra hh
  have he : (P∩Q).card=2 := by omega
  have hP' : P∩Q=P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hQ' : P∩Q=Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (hP'.symm.trans hQ')

private theorem pair_of_two_when_one_unique (R : Fin 3→Finset (Fin 4))
    (hCard : ∀ i,1≤(R i).card ∧ (R i).card≤2)
    (hOne : ∀ i j,(R i).card=1→(R j).card=1→i=j) :
    ∃ i j : Fin 3,i≠j ∧ (R i).card=2 ∧ (R j).card=2 := by
  by_cases h0 : (R 0).card=2
  · by_cases h1 : (R 1).card=2
    · exact ⟨0,1,by decide,h0,h1⟩
    · have h1' : (R 1).card=1 := by have hh:=hCard 1; omega
      have h2 : (R 2).card=2 := by
        have hh:=hCard 2
        by_contra hn
        have he : (R 2).card=1 := by omega
        exact (by decide : (1:Fin 3)≠2) (hOne 1 2 h1' he)
      exact ⟨0,2,by decide,h0,h2⟩
  · have h0' : (R 0).card=1 := by have hh:=hCard 0; omega
    have h1 : (R 1).card=2 := by
      have hh:=hCard 1
      by_contra hn
      have he : (R 1).card=1 := by omega
      exact (by decide : (0:Fin 3)≠1) (hOne 0 1 h0' he)
    have h2 : (R 2).card=2 := by
      have hh:=hCard 2
      by_contra hn
      have he : (R 2).card=1 := by omega
      exact (by decide : (0:Fin 3)≠2) (hOne 0 2 h0' he)
    exact ⟨1,2,by decide,h1,h2⟩

/-- The inverse support combinatorics for the traced donor with at least
three active positions and full union. All sets are literal subsets of
four coordinates. No tree classification or scalar assumptions. -/
theorem sparse_inverse_support_pair
    (A : Finset (Fin 4)) (R V : Fin 3→Finset (Fin 4))
    (hA : 3≤A.card)
    (hR : ∀ i,1≤(R i).card ∧ (R i).card≤2)
    (hV : ∀ i,2≤(V i).card)
    (hdisj : ∀ i,Disjoint (R i) (V i))
    (hDistinct : ∀ i j,i≠j→R i≠R j)
    (hSmall : ∀ i,(R i).card=1→Disjoint (R i) A)
    (hLarge : ∀ i,(R i).card=2→R i⊆A) :
    ∃ i j : Fin 3,i≠j ∧ (R i∩V j).card=1 ∧ (R j∩V i).card=1 := by
  have hAmax : A.card≤4 := by
    simpa using Finset.card_le_univ A
  have hVcomp (i : Fin 3) (hi : (R i).card=2) :
      V i=Finset.univ\R i := by
    have hle : V i⊆Finset.univ\R i := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hr
      exact Finset.disjoint_left.mp (hdisj i) hr hx
    apply Finset.eq_of_subset_of_card_le hle
    have hh : (Finset.univ\R i).card=2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hi]
    have hv := hV i
    omega
  have hPairs :
      ∃ i j : Fin 3,i≠j ∧ (R i).card=2 ∧ (R j).card=2 ∧ (R i∩R j).card=1 := by
    by_cases h3 : A.card=3
    · have hOne (i j : Fin 3) (hi : (R i).card=1) (hj : (R j).card=1) : i=j := by
        have hsub (k : Fin 3) (hk : (R k).card=1) : R k⊆Finset.univ\A := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ha=>Finset.disjoint_left.mp (hSmall k hk) hx ha⟩
        have hC : (Finset.univ\A).card=1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
          simp [h3]
        have hi' := Finset.eq_of_subset_of_card_le (hsub i hi) (by omega : (Finset.univ\A).card≤(R i).card)
        have hj' := Finset.eq_of_subset_of_card_le (hsub j hj) (by omega : (Finset.univ\A).card≤(R j).card)
        by_contra hn
        exact hDistinct i j hn (hi'.trans hj'.symm)
      obtain ⟨i,j,hij,hi,hj⟩ := pair_of_two_when_one_unique R hR hOne
      have hU : R i∪R j⊆A := Finset.union_subset (hLarge i hi) (hLarge j hj)
      have hUc := Finset.card_le_card hU
      have hEq := Finset.card_union_add_card_inter (R i) (R j)
      have hp : 0<(R i∩R j).card := by omega
      exact ⟨i,j,hij,hi,hj,card_two_inter_one hi hj (hDistinct i j hij) hp⟩
    · have h4 : A.card=4 := by omega
      have hFull : A=Finset.univ := Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by simpa using h4.ge)
      have hAll (i : Fin 3) : (R i).card=2 := by
        have hh:=hR i
        by_contra hn
        have hOne : (R i).card=1 := by omega
        have hD := hSmall i hOne
        rw [hFull] at hD
        have he : R i=∅ := by
          have hh := Finset.disjoint_iff_inter_eq_empty.mp hD
          simpa using hh
        rw [he,Finset.card_empty] at hOne
        omega
      have h01 : (0:Fin 3)≠1 := by decide
      have h02 : (0:Fin 3)≠2 := by decide
      have h12 : (1:Fin 3)≠2 := by decide
      by_cases hpos : 0<(R 0∩R 1).card
      · exact ⟨0,1,h01,hAll 0,hAll 1,card_two_inter_one (hAll 0) (hAll 1) (hDistinct 0 1 h01) hpos⟩
      · have hEq := Finset.card_union_add_card_inter (R 0) (R 1)
        have hUc : (R 0∪R 1).card=4 := by
          have ha:=hAll 0; have hb:=hAll 1
          omega
        have hU : R 0∪R 1=Finset.univ := Finset.eq_of_subset_of_card_le
          (Finset.subset_univ _) (by simpa using hUc.ge)
        have hp : 0<(R 0∩R 2).card := by
          by_contra hn
          have he : (R 0∩R 2).card=0 := by omega
          have hEmpty : R 0∩R 2=∅ := Finset.card_eq_zero.mp he
          have hsub : R 2⊆R 1 := by
            intro x hx
            have hu : x∈R 0∪R 1 := by rw [hU]; simp
            rcases Finset.mem_union.mp hu with h0|h1
            · have hh : x∈R 0∩R 2 := Finset.mem_inter.mpr ⟨h0,hx⟩
              rw [hEmpty] at hh
              exact False.elim (by simpa using hh)
            · exact h1
          have h1' : R 2=R 1 := Finset.eq_of_subset_of_card_le hsub (by rw [hAll 1,hAll 2])
          exact hDistinct 1 2 h12 h1'.symm
        exact ⟨0,2,h02,hAll 0,hAll 2,card_two_inter_one (hAll 0) (hAll 2) (hDistinct 0 2 h02) hp⟩
  obtain ⟨i,j,hij,hi,hj,hijc⟩ := hPairs
  have hDiff (P Q : Finset (Fin 4)) : P∩(Finset.univ\Q)=P\Q := by
    ext x
    simp
  refine ⟨i,j,hij,?_,?_⟩
  · rw [hVcomp j hj, hDiff]
    have h := Finset.card_sdiff_add_card_inter (s:=R i) (t:=R j)
    omega
  · rw [hVcomp i hi, hDiff]
    have h := Finset.card_sdiff_add_card_inter (s:=R j) (t:=R i)
    rw [Finset.inter_comm] at h
    omega

end SerialFour
#print axioms SerialFour.sparse_inverse_support_pair
