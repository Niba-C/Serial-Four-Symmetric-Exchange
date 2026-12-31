import SafeSerialFour.SafeCharFour
import SafeSerialFour.MonoEndpoint

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem no_reach_second_pure [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g h : J} (hT : pairTerm (B*A) g h≠0)
    (ha : ∀ i j,A i h≠0→A j h≠0→i=j)
    (hb : ∀ i j,B h i≠0→B h j≠0→i=j) :
    ∀ i j,¬(framePair A B g h).Reach i j := by
  intro i j hr
  obtain ⟨e,hS⟩ := senior_reachable_shape_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) hT ⟨i,j,hr⟩
  let C := (framePair A B g h).rowPerm e
  have ha' (i j : Fin 4) (hi : C.c i≠0) (hj : C.c j≠0) : i=j := e.injective (ha (e i) (e j) hi hj)
  have hb' (i j : Fin 4) (hi : C.d i≠0) (hj : C.d j≠0) : i=j := e.injective (hb (e i) (e j) hi hj)
  change C.OrderedSupport∨C.swapLabels.OrderedSupport∨C.swapFactors.OrderedSupport∨C.swapFactors.swapLabels.OrderedSupport at hS
  rcases hS with H|H|H|H
  · have he := hb' 0 2 H.2.2.2.2.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  · have he := ha' 0 2 H.1 H.2.2.1
    omega
  · have he := ha' 0 2 H.2.2.2.2.2.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  · have he := hb' 0 2 H.1 H.2.2.1
    omega

namespace MonoEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (E : MonoEndpoint A B)

theorem extension_has_local [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∃ i : Fin 3,A (E.row i) E.lastLabel≠0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨u,hu⟩ := (minimum_bilateral A B hMin).1 E.lastLabel
  have hd : A E.lastRow E.lastLabel≠0 := by
    rcases E.row_cases u with ⟨i,hi⟩|hi
    · exact False.elim (hu (hi.symm ▸ hn i))
    · exact hi ▸ hu
  obtain ⟨⟨v,hv,hv'⟩,_⟩ := minimum_no_pure_active A B hMin hd (E.lastB_ne hMin)
  rcases E.row_cases v with ⟨i,hi⟩|hi
  · exact hv' (hi.symm ▸ hn i)
  · exact hv hi

theorem extension_pureA [SafeCharFour K] (hMin : MinimumFailure A B)
    {i : Fin 3} (hi : A (E.row i) E.lastLabel≠0) :
    (∀ j : Fin 3,j≠i→A (E.row j) E.lastLabel=0) ∧ A E.lastRow E.lastLabel=0 := by
  have hz : ∀ j : Fin 3,j≠i→A (E.row j) E.lastLabel=0 := by
    intro j hji
    by_contra hj
    have hLast : A E.lastRow E.lastLabel≠0 := by
      intro h
      have he := E.extension_first_constraint hMin (Ne.symm hji) hj
      rw [h,mul_zero] at he
      exact mul_ne_zero hi (E.extraA_ne hMin i) he.symm
    obtain ⟨u,hu⟩ := (minimum_no_dense_any A B hMin E.lastLabel).1
    rcases E.row_cases u with ⟨t,ht⟩|ht
    · have hAt : A (E.row t) E.lastLabel=0 := ht ▸ hu
      by_cases hti : t=i
      · exact hi (hti ▸ hAt)
      · have he := E.extension_first_constraint hMin hti hi
        rw [hAt,zero_mul] at he
        exact mul_ne_zero (E.localA_ne t) hLast he
    · exact hLast (ht ▸ hu)
  obtain ⟨j,k,hij,hik,hjk⟩ := exists_other_labels3 i
  have he := E.extension_first_constraint hMin (Ne.symm hij) hi
  rw [hz j (Ne.symm hij),zero_mul] at he
  exact ⟨hz,(mul_eq_zero.mp he).resolve_left (E.localA_ne j)⟩

theorem extension_pureB [SafeCharFour K] (hMin : MinimumFailure A B)
    {i : Fin 3} (hi : A (E.row i) E.lastLabel≠0) :
    ∀ j : Fin 3,B E.lastLabel (E.row j)=0 := by
  obtain ⟨hAz,hAl⟩ := E.extension_pureA hMin hi
  have hBi : B E.lastLabel (E.row i)=0 := by
    by_contra hne
    obtain ⟨⟨u,hu,ha⟩,_⟩ := minimum_no_pure_active A B hMin hi hne
    rcases E.row_cases u with ⟨j,hj⟩|hj
    · exact ha (hj.symm ▸ hAz j (fun he=>hu (hj.trans (congrArg E.row he))))
    · exact ha (hj.symm ▸ hAl)
  intro j
  by_cases hji : j=i
  · simpa [hji] using hBi
  · by_contra hBj
    obtain ⟨k,hjk,hik⟩ := exists_third3 j i hji
    have hR : (framePair A B (E.label j) E.lastLabel).Reach (E.row j) (E.row i) := by
      refine ⟨?_,Or.inl (Or.inl (mul_ne_zero (E.localA_ne j) (E.localB_ne j j)))⟩
      change (A (E.row j) (E.label j)*A (E.row i) E.lastLabel-
        A (E.row j) E.lastLabel*A (E.row i) (E.label j))*
        (B (E.label j) (E.row j)*B E.lastLabel (E.row i)-
        B (E.label j) (E.row i)*B E.lastLabel (E.row j))≠0
      have he : A (E.row i) (E.label j)=0 := E.mono i j (Ne.symm hji)
      rw [he,mul_zero,sub_zero,hBi,mul_zero,zero_sub]
      exact mul_ne_zero (mul_ne_zero (E.localA_ne j) hi) (neg_ne_zero.mpr (mul_ne_zero (E.localB_ne j i) hBj))
    have ha : (A.submatrix ![E.row j,E.row i,E.lastRow] ![E.label j,E.lastLabel,E.label k]).det≠0 := by
      have he : (A.submatrix ![E.row j,E.row i,E.lastRow] ![E.label j,E.lastLabel,E.label k]).det =
          A (E.row j) (E.label j)*A (E.row i) E.lastLabel*A E.lastRow (E.label k) := by
        rw [Matrix.det_fin_three]
        have h1 : A (E.row j) (E.label k)=0 := E.mono j k hjk
        have h2 : A (E.row i) (E.label j)=0 := E.mono i j (Ne.symm hji)
        have h3 : A (E.row i) (E.label k)=0 := E.mono i k hik
        simp [Matrix.submatrix_apply,h1,h2,h3,hAz j hji,hAl]
      rw [he]
      exact mul_ne_zero (mul_ne_zero (E.localA_ne j) hi) (E.extraA_ne hMin k)
    have hb : (B.submatrix ![E.label j,E.lastLabel,E.label k] ![E.row j,E.row i,E.lastRow]).det≠0 := by
      have he : (B.submatrix ![E.label j,E.lastLabel,E.label k] ![E.row j,E.row i,E.lastRow]).det =
          -B E.lastLabel E.lastRow*(B (E.label j) (E.row j)*B (E.label k) (E.row i)-
            B (E.label j) (E.row i)*B (E.label k) (E.row j)) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,E.extraB_zero hMin j,E.extraB_zero hMin k]
        ring
      rw [he]
      exact mul_ne_zero (neg_ne_zero.mpr (E.lastB_ne hMin)) (E.nonprincipalB hji hjk hik)
    exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 (E.row_ne hji)
      (E.row_ne_last j) (E.row_ne hjk) (E.row_ne_last i) (E.row_ne hik) (Ne.symm (E.row_ne_last k))
      hR ⟨ha,hb⟩ (E.full_order hji hjk hik))

include E in theorem impossible [SafeCharFour K] (hMin : MinimumFailure A B) : False := by
  obtain ⟨i,hi⟩ := E.extension_has_local hMin
  obtain ⟨hAz,hAl⟩ := E.extension_pureA hMin hi
  have hBz := E.extension_pureB hMin hi
  have ha (u : Fin 4) (hne : u≠E.row i) : A u E.lastLabel=0 := by
    rcases E.row_cases u with ⟨j,hj⟩|hj
    · exact hj.symm ▸ hAz j (fun he=>hne (hj.trans (congrArg E.row he)))
    · exact hj.symm ▸ hAl
  have hb (u : Fin 4) (hne : u≠E.lastRow) : B E.lastLabel u=0 := by
    rcases E.row_cases u with ⟨j,hj⟩|hj
    · exact hj.symm ▸ hBz j
    · exact False.elim (hne hj)
  have ht : (B*A) E.lastLabel E.lastLabel=0 := by
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro u
    by_cases hu : u=E.row i
    · rw [hu,hBz i,zero_mul]
    · rw [ha u hu,mul_zero]
  have hgd : (B*A) (E.label i) E.lastLabel≠0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (E.row i)]
    · exact mul_ne_zero (E.localB_ne i i) hi
    · intro u _ hu; rw [ha u hu,mul_zero]
    · simp
  have hdg : (B*A) E.lastLabel (E.label i)≠0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single E.lastRow]
    · exact mul_ne_zero (E.lastB_ne hMin) (E.extraA_ne hMin i)
    · intro u _ hu; rw [hb u hu,zero_mul]
    · simp
  have hT : pairTerm (B*A) (E.label i) E.lastLabel≠0 := by
    simp [pairTerm,ht,hgd,hdg]
  have hR : (framePair A B (E.label i) E.lastLabel).Reach (E.row i) E.lastRow := by
    refine ⟨?_,Or.inl (Or.inl (E.active i))⟩
    change (A (E.row i) (E.label i)*A E.lastRow E.lastLabel-
      A (E.row i) E.lastLabel*A E.lastRow (E.label i))*
      (B (E.label i) (E.row i)*B E.lastLabel E.lastRow-
      B (E.label i) E.lastRow*B E.lastLabel (E.row i))≠0
    rw [hAl,mul_zero,zero_sub,E.extraB_zero hMin i,zero_mul,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hi (E.extraA_ne hMin i)))
      (mul_ne_zero (E.localB_ne i i) (E.lastB_ne hMin))
  exact no_reach_second_pure A B hMin hT
    (fun u v hu hv=>by
      have h1 : u=E.row i := by_contra (fun h=>hu (ha u h))
      have h2 : v=E.row i := by_contra (fun h=>hv (ha v h))
      exact h1.trans h2.symm)
    (fun u v hu hv=>by
      have h1 : u=E.lastRow := by_contra (fun h=>hu (hb u h))
      have h2 : v=E.lastRow := by_contra (fun h=>hv (hb v h))
      exact h1.trans h2.symm)
    _ _ hR

end MonoEndpoint
end
end SafeSerialFour

#print axioms SafeSerialFour.MonoEndpoint.impossible
