import SafeSerialFour.PairViable

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type*} [Field K]
namespace PairData
variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

/-- All complementary axes to reached pairs are opposite pure units. -/
def OppAtReach (C : PairData K) (U : Matrix (Fin 2) (Fin 4) K)
    (V : Matrix (Fin 4) (Fin 2) K) : Prop :=
  ∀ i j k l, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    C.Reach i j → (Off01 U V k∧Off10 U V l)∨(Off10 U V k∧Off01 U V l)

theorem perm_oppAtReach (h : C.OppAtReach U V) (e : Equiv.Perm (Fin 4)) :
    (C.rowPerm e).OppAtReach (permU U e) (permV V e) := by
  intro i j k l hij hik hil hjk hjl hkl hr
  exact h (e i) (e j) (e k) (e l) (e.injective.ne hij) (e.injective.ne hik)
    (e.injective.ne hil) (e.injective.ne hjk) (e.injective.ne hjl) (e.injective.ne hkl) hr

theorem axis_oppAtReach (h : C.OppAtReach U V) :
    C.OppAtReach (axisU U) (axisV V) := by
  intro i j k l hij hik hil hjk hjl hkl hr
  rcases h i j k l hij hik hil hjk hjl hkl hr with H|H
  · exact Or.inr ⟨axis_off10 H.1,axis_off01 H.2⟩
  · exact Or.inl ⟨axis_off01 H.1,axis_off10 H.2⟩

/-- Triangle of forbidden external pairs is impossible, so a full endpoint
cannot contain both a donor active at all other rows and a donor active at
its missing row. -/
theorem missing_row_not_other_active (hOpp : C.OppAtReach U V)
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

def Missing (C : PairData K) (k : Fin 4) : Prop :=
  C.a k=0 ∧ C.b k=0 ∧ C.c k≠0 ∧ C.d k=0 ∧ (∀ i≠k,C.alpha i≠0)

theorem missing_perm (h : C.Missing k) (e : Equiv.Perm (Fin 4)) {k' : Fin 4}
    (he : e k'=k) : (C.rowPerm e).Missing k' := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [rowPerm,he] using h.1
  · simpa [rowPerm,he] using h.2.1
  · simpa [rowPerm,he] using h.2.2.1
  · simpa [rowPerm,he] using h.2.2.2.1
  · intro i hi
    rw [perm_alpha]
    exact h.2.2.2.2 (e i) (fun hh=>hi (e.injective (hh.trans he.symm)))

theorem missing_no_reach_k {k : Fin 4} (h : C.Missing k) :
    ∀ i, ¬ C.Reach i k := by
  intro i hr
  exact hr.1 (by simp [pairWeight,minorB,h.2.1,h.2.2.2.1])

/-- Normalized fixed-row missing case: row 3 is missing for the first
atom and is column-only nonzero for the second. The triangular quotient
and pure external pairs force every purported reach to contradict a kernel
equation. -/
theorem missing_fixed_contradiction
    (hM : C.Missing 3) (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (hOpp : C.OppAtReach U V) (htri : (U*V) 1 0=0) (hr : C.Reach 0 1) : False := by
  have hOff := hOpp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr
  have hα0 : C.alpha 0≠0 := hM.2.2.2.2 0 (by decide)
  have hα1 : C.alpha 1≠0 := hM.2.2.2.2 1 (by decide)
  obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hα0
  obtain ⟨ha1,hb1⟩ := mul_ne_zero_iff.mp hα1
  rcases hOff with ⟨h2,h3⟩|⟨h2,h3⟩
  · have hcross : U 1 0*V 0 0≠0∨U 1 1*V 1 0≠0 := by
      by_contra hn
      push_neg at hn
      have hh := htri
      simp [Matrix.mul_apply,Fin.sum_univ_four,hn.1,hn.2,h2.2.1] at hh
      exact hh.elim h3.2.1 h3.2.2.1
    rcases hcross with hc|hc
    · have hC := compatible_of_cross (mul_ne_zero_iff.mp hc) h2
      have hw := (hcomp 1 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).mpr hC
      exact missing_no_reach_k hM 1 ⟨hw,Or.inl (Or.inl hα1)⟩
    · have hC := compatible_of_cross (mul_ne_zero_iff.mp hc) h2
      have hw := (hcomp 0 3 1 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).mpr hC
      exact missing_no_reach_k hM 0 ⟨hw,Or.inl (Or.inl hα0)⟩
  · have hcross : U 1 0*V 0 0≠0∨U 1 1*V 1 0≠0 := by
      by_contra hn
      push_neg at hn
      have hh := htri
      simp [Matrix.mul_apply,Fin.sum_univ_four,hn.1,hn.2,h3.2.1] at hh
      exact hh.elim h2.2.1 h2.2.2.1
    have hKa := congrFun hker.1 0
    have hKc := congrFun hker.2.1 0
    rcases hcross with hc|hc
    · have hC := compatible_of_cross (mul_ne_zero_iff.mp hc) h3
      have hw := (hcomp 1 2 0 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).mpr hC
      have hh := hOpp 1 2 0 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ⟨hw,Or.inl (Or.inl hα1)⟩
      have h0 : Off10 U V 0 := by
        rcases hh with H|H
        · exact False.elim (off01_not_off10 h3 H.2)
        · exact H.1
      have hU01 : U 0 1=0 := by
        have h := hKa
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h0.1,h2.1,hM.1] at h
        exact h.resolve_right ha1
      have hz : U 0 3*C.c 3=0 := by
        simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h0.1,h2.1,hU01] using hKc
      exact mul_ne_zero h3.1 hM.2.2.1 hz
    · have hC := compatible_of_cross (mul_ne_zero_iff.mp hc) h3
      have hw := (hcomp 0 2 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).mpr hC
      have hh := hOpp 0 2 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ⟨hw,Or.inl (Or.inl hα0)⟩
      have h1 : Off10 U V 1 := by
        rcases hh with H|H
        · exact False.elim (off01_not_off10 h3 H.2)
        · exact H.1
      have hU00 : U 0 0=0 := by
        have h := hKa
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h1.1,h2.1,hM.1] at h
        exact h.resolve_right ha0
      have hz : U 0 3*C.c 3=0 := by
        simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h1.1,h2.1,hU00] using hKc
      exact mul_ne_zero h3.1 hM.2.2.1 hz

theorem missing_no_reach {k : Fin 4} (hM : C.Missing k)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (hOpp : C.OppAtReach U V) (htri : (U*V) 0 1=0∨(U*V) 1 0=0) :
    ∀ i j, ¬C.Reach i j := by
  intro i j hr
  have hij := reach_ne hr
  have hik : i≠k := fun he=>missing_no_reach_k hM j (he ▸ reach_symm.mp hr)
  have hjk : j≠k := fun he=>missing_no_reach_k hM i (he ▸ hr)
  obtain ⟨t,hit,hjt,hkt⟩ := exists_fourth i j k hij hik hjk
  obtain ⟨e,he0,he1,he2,he3⟩ := exists_perm_four i j t k hij hit hik hjt hjk (Ne.symm hkt)
  have hm := missing_perm hM e he3
  have hk' := perm_kernel hker e
  have hc' := perm_complements hcomp e
  have hop' := perm_oppAtReach hOpp e
  have hr' : (C.rowPerm e).Reach 0 1 := by simpa [he0,he1] using hr
  rcases htri with ht|ht
  · have ht' : (axisU (permU U e)*axisV (permV V e)) 1 0=0 := by
      simpa [axis_mul,perm_mul] using ht
    exact missing_fixed_contradiction hm (axis_kernel hk') (axis_complements hc')
      (axis_oppAtReach hop') ht' hr'
  · have ht' : (permU U e*permV V e) 1 0=0 := by simpa only [perm_mul] using ht
    exact missing_fixed_contradiction hm hk' hc' hop' ht' hr'

end PairData
end
end SafeSerialFour

#print axioms SafeSerialFour.PairData.missing_row_not_other_active
#print axioms SafeSerialFour.PairData.missing_no_reach
