import SerialFour.PairViable

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K : Type*} [Field K]
namespace PairData
variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

/-- All complementary axes to reached pairs are opposite pure units. -/
def OppAtReachCharThree (C : PairData K) (U : Matrix (Fin 2) (Fin 4) K)
    (V : Matrix (Fin 4) (Fin 2) K) : Prop :=
  ∀ i j k l, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    C.Reach i j → (Off01 U V k∧Off10 U V l)∨(Off10 U V k∧Off01 U V l)

theorem perm_oppAtReachCharThree (h : C.OppAtReachCharThree U V) (e : Equiv.Perm (Fin 4)) :
    (C.rowPerm e).OppAtReachCharThree (permU U e) (permV V e) := by
  intro i j k l hij hik hil hjk hjl hkl hr
  exact h (e i) (e j) (e k) (e l) (e.injective.ne hij) (e.injective.ne hik)
    (e.injective.ne hil) (e.injective.ne hjk) (e.injective.ne hjl) (e.injective.ne hkl) hr

theorem axis_oppAtReachCharThree (h : C.OppAtReachCharThree U V) :
    C.OppAtReachCharThree (axisU U) (axisV V) := by
  intro i j k l hij hik hil hjk hjl hkl hr
  rcases h i j k l hij hik hil hjk hjl hkl hr with H|H
  · exact Or.inr ⟨axis_off10 H.1,axis_off01 H.2⟩
  · exact Or.inl ⟨axis_off01 H.1,axis_off10 H.2⟩

/-- Triangle of forbidden external pairs is impossible, so a full endpoint
cannot contain both a donor active at all other rows and a donor active at
its missing row. -/
theorem missing_row_not_other_active_charThree (hOpp : C.OppAtReachCharThree U V)
    {k : Fin 4} (ha : C.a k=0) (hb : C.b k=0)
    (hd : ∀ i≠k,C.alpha i≠0) : C.beta k=0 := by
  by_contra hn
  have hr (i : Fin 4) (hi : i≠k) : C.Reach k i := by
    have hα := mul_ne_zero_iff.mp (hd i hi)
    have hβ := mul_ne_zero_iff.mp hn
    refine ⟨?_,Or.inl (Or.inr hn)⟩
    unfold pairWeight minorA minorB
    simp [ha,hb,hα.1,hα.2,hβ.1,hβ.2]
  obtain ⟨i,hi⟩ := exists_ne k
  obtain ⟨j,l,hkj,hkl,hij,hil,hjl⟩ := exists_complement_pair k i (Ne.symm hi)
  have h1 := hOpp k i j l (Ne.symm hi) hkj hkl hij hil hjl (hr i hi)
  have h2 := hOpp k j i l hkj (Ne.symm hi) hkl (Ne.symm hij) hjl hil (hr j (Ne.symm hkj))
  have h3 := hOpp k l i j hkl (Ne.symm hi) hkj (Ne.symm hil) (Ne.symm hjl)
    hij (hr l (Ne.symm hkl))
  rcases h1 with h|h
  · have hi' : Off01 U V i := by
      rcases h2 with H|H
      · exact H.1
      · exact False.elim (off01_not_off10 H.2 h.2)
    rcases h3 with H|H
    · exact off01_not_off10 h.1 H.2
    · exact off01_not_off10 hi' H.1
  · have hi' : Off10 U V i := by
      rcases h2 with H|H
      · exact False.elim (off01_not_off10 h.2 H.2)
      · exact H.1
    rcases h3 with H|H
    · exact off01_not_off10 H.1 hi'
    · exact off01_not_off10 H.2 h.1


end PairData
end
end SerialFour
#print axioms SerialFour.PairData.missing_row_not_other_active_charThree
