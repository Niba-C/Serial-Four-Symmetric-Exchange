import SerialFour.ProjectionActual
import SerialFour.TraceEndpoint
import SerialFour.CharThreeScalar
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix

namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem singleton_principal_det (P : Matrix J J K) (g : J) :
    (principal P ({g}:Finset J)).det = P g g := by
  let f : Fin 1 → ↥({g}:Finset J) := fun _ => ⟨g,by simp⟩
  have hi : Function.Injective f := by
    intro i j _
    fin_cases i <;> fin_cases j <;> rfl
  have hs : Function.Surjective f := by
    intro x
    exact ⟨0,Subtype.ext (Finset.mem_singleton.mp x.property).symm⟩
  let e : Fin 1 ≃ ↥({g}:Finset J) := Equiv.ofBijective f ⟨hi,hs⟩
  rw [←Matrix.det_submatrix_equiv_self e,Matrix.det_fin_one]
  rfl

/-- Full literal common endpoint gives a nonzero principal Gram minor of
cardinality four containing exactly the chosen donor labels. -/
theorem principal_of_full_endpoint
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0) :
    ∃ T : Finset J, (∀g ∈ Set.range f,g∈T) ∧ T.card=4 ∧
      (principal (B*A) T).det≠0 := by
  classical
  let T : Finset J := Finset.univ.map f
  have hfT (i : Fin 4) : f i∈T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let f' : Fin 4 → ↥T := fun i=>⟨f i,hfT i⟩
  have hi : Function.Injective f' := fun i j h=>f.injective (congrArg Subtype.val h)
  have hs : Function.Surjective f' := by
    intro x
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp x.property
    exact ⟨i,Subtype.ext he⟩
  let e : Fin 4 ≃ ↥T := Equiv.ofBijective f' ⟨hi,hs⟩
  refine ⟨T,?_,by simp [T],?_⟩
  · rintro g ⟨i,hi⟩
    exact hi ▸ hfT i
  · rw [←Matrix.det_submatrix_equiv_self e]
    change ((B*A).submatrix f f).det≠0
    rw [show (B*A).submatrix f f=(B.submatrix f id)*(A.submatrix id f) from
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.det_mul]
    exact mul_ne_zero hB hA

/-- One principal step except for the exceptional cardinality-one case.
For n=4 all multipliers here are nonzero in a field of characteristic
other than two, even in characteristic three. -/
theorem gram_principal_insert_ne_one
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (h2 : (2:K)≠0) (S : Finset J)
    (hS : (principal (B*A) S).det≠0) (hk : S.card<4) (hNot : S.card≠1) :
    ∃ j : J,j∉S ∧ (principal (B*A) (insert j S)).det≠0 := by
  apply exists_principal_insert (B*A) (gram_idempotent A B hAB) S hS
  rw [gram_trace A B hAB]
  apply sub_ne_zero.mpr
  intro h
  have hCases : S.card=0∨S.card=2∨S.card=3 := by omega
  rcases hCases with hh|hh|hh
  · rw [hh,Nat.cast_zero] at h
    have h4 : (4:K)≠0 := by rw [show (4:K)=2*2 by ring]; exact mul_ne_zero h2 h2
    exact h4 h
  · rw [hh] at h
    change (4:K)=2 at h
    exact h2 (by linear_combination h)
  · rw [hh] at h
    change (4:K)=3 at h
    exact (one_ne_zero : (1:K)≠0) (by linear_combination h)

/-- Complete a nonzero principal minor to a full endpoint. The singleton
case uses the characteristic-free determinant-difference lemma; every
other step has multiplier 4,2,1. No division by 3. -/
theorem gram_principal_extend_neTwo
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (h2 : (2:K)≠0) (S : Finset J)
    (hS : (principal (B*A) S).det≠0) (hk : S.card≤4) :
    ∃ T : Finset J,S⊆T ∧ T.card=4 ∧ (principal (B*A) T).det≠0 := by
  generalize hd : 4-S.card=d
  induction d generalizing S with
  | zero =>
    exact ⟨S,fun _ h=>h,by omega,hS⟩
  | succ d ih =>
    by_cases hOne : S.card=1
    · obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hOne
      have ht : (B*A) g g≠0 := by
        rwa [hg,singleton_principal_det] at hS
      obtain ⟨f,hgf,ha,hb⟩ := gram_trace_nonzero_full_endpoint A B hAB g ht
      obtain ⟨T,hTinc,hTcard,hTdet⟩ := principal_of_full_endpoint A B f ha hb
      refine ⟨T,?_,hTcard,hTdet⟩
      rw [hg]
      intro i hi
      have he : i=g := Finset.mem_singleton.mp hi
      exact he.symm ▸ hTinc g hgf
    · obtain ⟨j,hj,hjdet⟩ := gram_principal_insert_ne_one A B hAB h2 S hS (by omega) hOne
      have hc : (insert j S).card=S.card+1 := Finset.card_insert_of_notMem hj
      obtain ⟨T,hST,hTcard,hTdet⟩ := ih (insert j S) hjdet (by omega) (by omega)
      exact ⟨T,fun i hi=>hST (Finset.mem_insert_of_mem hi),hTcard,hTdet⟩

theorem gram_principal_extend_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (S : Finset J) (hS : (principal (B*A) S).det≠0) (hk : S.card≤4) :
    ∃ T : Finset J,S⊆T ∧ T.card=4 ∧ (principal (B*A) T).det≠0 :=
  gram_principal_extend_neTwo A B hAB CharThree.two_ne S hS hk

end
end SerialFour
#print axioms SerialFour.gram_principal_extend_neTwo
#print axioms SerialFour.gram_principal_extend_charThree
