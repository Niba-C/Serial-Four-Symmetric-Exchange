import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.PairMulti

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K : Type*} [Field K]

namespace PairData

variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

def BothActive (C : PairData K) : Prop := (∃ i, C.alpha i ≠ 0) ∧ (∃ i, C.beta i ≠ 0)

theorem rowPerm_bothActive (C : PairData K) (e : Equiv.Perm (Fin 4)) :
    (C.rowPerm e).BothActive ↔ C.BothActive := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨⟨e i,hi⟩,⟨e j,hj⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨⟨e.symm i,by simpa using hi⟩,⟨e.symm j,by simpa using hj⟩⟩

theorem UniqueChart.not_both_active (H : UniqueChart C U V) : ¬ C.BothActive := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  rcases H.unique_activity with h | h
  · exact hj (h.2 j)
  · exact hi (h.2 i)

/-- Exclude two active labels in the fixed orientation of a unique reachable pair. -/
theorem upper_unique_not_both
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (h2 : Off01 U V 2) (h3 : Off10 U V 3)
    (htri : (U*V) 1 0 = 0) (hdet : (U*V).det ≠ 0)
    (hreach : C.Reach 0 1)
    (huniq : ∀ i j, C.Reach i j → (i=0∧j=1)∨(i=1∧j=0)) : ¬ C.BothActive := by
  have hcross : U 1 0 * V 0 0 ≠ 0 ∨ U 1 1 * V 1 0 ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hh := htri
    simp [Matrix.mul_apply,Fin.sum_univ_four,hn.1,hn.2,h2.2.1] at hh
    exact hh.elim h3.2.1 h3.2.2.1
  rcases hcross with hc | hc
  · exact (show UniqueChart C U V from ⟨hker,hcomp,h2,h3,htri,hdet,hc,hreach,huniq⟩).not_both_active
  · let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have he0 : e 0 = 1 := by decide
    have he1 : e 1 = 0 := by decide
    have he2 : e 2 = 2 := by decide
    have he3 : e 3 = 3 := by decide
    have hchart : UniqueChart (C.rowPerm e) (permU U e) (permV V e) := by
      refine ⟨perm_kernel hker e,perm_complements hcomp e,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [Off01,permU,permV,he2] using h2
      · simpa [Off10,permU,permV,he3] using h3
      · simpa only [perm_mul] using htri
      · simpa only [perm_mul] using hdet
      · simpa [permU,permV,he0] using hc
      · simpa [he0,he1] using reach_symm.mp hreach
      · intro i j hh
        rcases huniq (e i) (e j) (by simpa using hh) with h | h
        · exact Or.inr ⟨e.injective (h.1.trans he1.symm),e.injective (h.2.trans he0.symm)⟩
        · exact Or.inl ⟨e.injective (h.1.trans he0.symm),e.injective (h.2.trans he1.symm)⟩
    intro h
    exact hchart.not_both_active ((rowPerm_bothActive C e).mpr h)

/-- Relabel the four rows into the unique upper-triangular chart. -/
theorem upper_not_both {r s t u : Fin 4}
    (hrs : r≠s) (hrt : r≠t) (hru : r≠u) (hst : s≠t) (hsu : s≠u) (htu : t≠u)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (ht : Off01 U V t) (hu : Off10 U V u)
    (htri : (U*V) 1 0=0) (hdet : (U*V).det≠0) (hreach : C.Reach r s)
    (huniq : ∀ i j, C.Reach i j → (i=r∧j=s)∨(i=s∧j=r)) : ¬ C.BothActive := by
  obtain ⟨e,her,hes,het,heu⟩ := exists_perm_four r s t u hrs hrt hru hst hsu htu
  have hh : ¬ (C.rowPerm e).BothActive := by
    apply upper_unique_not_both (perm_kernel hker e) (perm_complements hcomp e)
    · simpa [Off01,permU,permV,het] using ht
    · simpa [Off10,permU,permV,heu] using hu
    · simpa only [perm_mul] using htri
    · simpa only [perm_mul] using hdet
    · simpa [her,hes] using hreach
    · intro i j h
      rcases huniq (e i) (e j) (by simpa using h) with hh | hh
      · exact Or.inl ⟨e.injective (hh.1.trans her.symm),e.injective (hh.2.trans hes.symm)⟩
      · exact Or.inr ⟨e.injective (hh.1.trans hes.symm),e.injective (hh.2.trans her.symm)⟩
  exact fun h => hh ((rowPerm_bothActive C e).mpr h)

/-- Full algebraic obstruction for a genuine normalized paired quotient.
No separate purity or triangularity assumption is needed. -/
theorem not_both_of_projected [CharP K 3] {D : Type*} [Fintype D]
    (A : Matrix (Fin 2) D K) (B : Matrix D (Fin 2) K)
    {g h : D} (hNorm : NormalizedPair A B g h)
    (hC : A*B=U*V) (hdet : (U*V).det≠0)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (hforb : ∀ i j k, C.Reach i j → k≠i → k≠j → Forbidden A B U V k)
    (hReach : ∃ i j, C.Reach i j) : ¬ C.BothActive := by
  have hdetAB : (A*B).det≠0 := by rwa [hC]
  obtain ⟨r,hr⟩ := exists_not_forbidden hC hdetAB
  have hcenter i j (hh : C.Reach i j) : i=r∨j=r := by
    by_contra hn
    push_neg at hn
    exact hr (hforb i j r hh (Ne.symm hn.1) (Ne.symm hn.2))
  obtain ⟨i,j,hij⟩ := hReach
  obtain ⟨s,hs⟩ : ∃ s, C.Reach r s := by
    rcases hcenter i j hij with hi | hj
    · exact ⟨j,hi ▸ hij⟩
    · exact ⟨i,reach_symm.mp (hj ▸ hij)⟩
  have hrs := reach_ne hs
  have hoff i j k l (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k)
      (hjl : j≠l) (hkl : k≠l) (hh : C.Reach i j) :
      (Off01 U V k ∧ Off10 U V l)∨(Off10 U V k ∧ Off01 U V l) :=
    forbidden_pair_opposite hNorm (hforb i j k hh (Ne.symm hik) (Ne.symm hjk))
      (hforb i j l hh (Ne.symm hil) (Ne.symm hjl)) ((hcomp i j k l hij hik hil hjk hjl hkl).mp hh.1)
  obtain ⟨t,u,hrt,hru,hst,hsu,htu⟩ := exists_complement_pair r s hrs
  have hft := hforb r s t hs (Ne.symm hrt) (Ne.symm hst)
  have hfu := hforb r s u hs (Ne.symm hru) (Ne.symm hsu)
  have hO := hoff r s t u hrs hrt hru hst hsu htu hs
  have htri : (U*V) 0 1 = 0 ∨ (U*V) 1 0=0 := by
    rw [←hC]
    rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact triangular_of_forbidden_opposite hNorm hft hfu ht hu
    · exact triangular_of_forbidden_opposite hNorm hfu hft hu ht
  have huniq := unique_reach_of_center hker hcomp htri hdet hs hcenter hoff
  rcases htri with h | h
  · have ht' : (axisU U*axisV V) 1 0 = 0 := by simpa [axis_mul] using h
    have hd' : (axisU U*axisV V).det ≠ 0 := by simpa [axis_det] using hdet
    rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact upper_not_both hrs hru hrt hsu hst (Ne.symm htu) (axis_kernel hker)
        (axis_complements hcomp) (axis_off01 hu) (axis_off10 ht) ht' hd' hs huniq
    · exact upper_not_both hrs hrt hru hst hsu htu (axis_kernel hker)
        (axis_complements hcomp) (axis_off01 ht) (axis_off10 hu) ht' hd' hs huniq
  · rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact upper_not_both hrs hrt hru hst hsu htu hker hcomp ht hu h hdet hs huniq
    · exact upper_not_both hrs hru hrt hsu hst (Ne.symm htu) hker hcomp hu ht h hdet hs huniq

theorem gram_zero_of_projected_both [CharP K 3] {D : Type*} [Fintype D]
    (A : Matrix (Fin 2) D K) (B : Matrix D (Fin 2) K)
    {g h : D} (hNorm : NormalizedPair A B g h)
    (hC : A*B=U*V) (hdet : (U*V).det≠0)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (hforb : ∀ i j k, C.Reach i j → k≠i → k≠j → Forbidden A B U V k)
    (hBoth : C.BothActive) : C.gramDet=0 := by
  by_contra hn
  exact not_both_of_projected A B hNorm hC hdet hker hcomp hforb
    (reaches_of_both_active hn hBoth.1 hBoth.2) hBoth

end PairData
end
end SerialFour

#print axioms SerialFour.PairData.not_both_of_projected
#print axioms SerialFour.PairData.gram_zero_of_projected_both
