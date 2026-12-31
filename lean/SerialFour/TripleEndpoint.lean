import SerialFour.ProjectionCharThree
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.PrincipalCycle
import SerialFour.FlagFour

open Matrix
open scoped BigOperators Matrix

namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Reorder a full paired endpoint to put any prescribed two of its
distinct labels first. No Gram pair determinant assumption is needed. -/
theorem pairEndpoint_of_range [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det ≠ 0)
    (hB : (B.submatrix f id).det ≠ 0)
    {g h : J} (hne : g ≠ h) (hg : g ∈ Set.range f) (hh : h ∈ Set.range f) :
    Nonempty (PairEndpoint A B g h) := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,hj⟩ := hh
  have hij : i ≠ j := by
    intro he
    exact hne (hi.symm.trans (he ▸ hj))
  obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ := PairData.exists_complement_pair i j hij
  obtain ⟨r,hr0,hr1,_,_⟩ := PairData.exists_perm_four i j k l hij hik hil hjk hjl hkl
  let d := r.toEmbedding.trans f
  have hdA : A.submatrix id d = (A.submatrix id f).submatrix id r := rfl
  have hdB : B.submatrix d id = (B.submatrix f id).submatrix r id := rfl
  have hd0 : d 0 = g := by change f (r 0) = g; rw [hr0,hi]
  have hd1 : d 1 = h := by change f (r 1) = h; rw [hr1,hj]
  exact ⟨⟨d,hd0,hd1,hdA.symm ▸ (col_perm_det_ne_zero _ r).mpr hA,
    hdB.symm ▸ (row_perm_det_ne_zero _ r).mpr hB⟩⟩

/-- A nonzero triple principal determinant has a literal paired full
endpoint whose first three original donor labels are exactly the triple. -/
theorem tripleEndpoint_exists [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    {g h p : J} (hT : tripleTerm (B*A) g h p ≠ 0) :
    ∃ q : J, PairedFull A B g h p q := by
  classical
  have hgh : g ≠ h := by
    intro he
    exact hT (tripleTerm_repeat (B*A) g h p (Or.inl he))
  have hgp : g ≠ p := by
    intro he
    exact hT (tripleTerm_repeat (B*A) g h p (Or.inr (Or.inl he)))
  have hhp : h ≠ p := by
    intro he
    exact hT (tripleTerm_repeat (B*A) g h p (Or.inr (Or.inr he)))
  let S : Finset J := {g,h,p}
  have hS : S.card = 3 := by simp [S,hgh,hgp,hhp]
  have hSdet : (principal (B*A) S).det ≠ 0 := by
    rw [show S = {g,h,p} from rfl,tripleTerm_principal _ _ _ _ hgh hgp hhp]
    exact hT
  obtain ⟨T,hST,hTc,hTd⟩ := gram_principal_extend_charThree A B hAB S hSdet (by omega)
  have hc : (T\S).card = 1 := by
    have hh := Finset.card_sdiff_add_card_eq_card hST
    omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hc
  have hqT : q ∈ T\S := by rw [hq]; simp
  have hqN := (Finset.mem_sdiff.mp hqT).2
  have hgq : g ≠ q := fun e => hqN (e ▸ (by simp [S]))
  have hhq : h ≠ q := fun e => hqN (e ▸ (by simp [S]))
  have hpq : p ≠ q := fun e => hqN (e ▸ (by simp [S]))
  let f := emb4 g h p q hgh hgp hgq hhp hhq hpq
  have hfT : ∀ i, f i ∈ T := by
    intro i
    fin_cases i
    · exact hST (by change g ∈ ({g,h,p}:Finset J); simp)
    · exact hST (by change h ∈ ({g,h,p}:Finset J); simp)
    · exact hST (by change p ∈ ({g,h,p}:Finset J); simp)
    · exact (Finset.mem_sdiff.mp hqT).1
  let f' : Fin 4 → ↥T := fun i => ⟨f i,hfT i⟩
  have hfInj : Function.Injective f' := fun i j he => f.injective (congrArg Subtype.val he)
  have hfSurj : Function.Surjective f' := by
    intro j
    by_cases hj : j.val ∈ S
    · simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with hh|hh|hh
      · exact ⟨0,Subtype.ext hh.symm⟩
      · exact ⟨1,Subtype.ext hh.symm⟩
      · exact ⟨2,Subtype.ext hh.symm⟩
    · have hh : j.val ∈ T\S := Finset.mem_sdiff.mpr ⟨j.property,hj⟩
      rw [hq,Finset.mem_singleton] at hh
      exact ⟨3,Subtype.ext hh.symm⟩
  let e : Fin 4 ≃ ↥T := Equiv.ofBijective f' ⟨hfInj,hfSurj⟩
  have hdet : ((B*A).submatrix f f).det ≠ 0 :=
    (Matrix.det_submatrix_equiv_self e (principal (B*A) T)).symm ▸ hTd
  have heq : (B*A).submatrix f f = B.submatrix f id * A.submatrix id f := by ext i j; rfl
  rw [heq,Matrix.det_mul] at hdet
  exact ⟨q,(mul_ne_zero_iff.mp hdet).2,(mul_ne_zero_iff.mp hdet).1⟩

/-- Every paired full endpoint yields a PairEndpoint for any two of its
named labels; this convenient special case keeps labels one and three. -/
theorem pairedFull_first_third [CharP K 3]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h p q : J} (hFull : PairedFull A B g h p q) :
    Nonempty (PairEndpoint A B g p) := by
  let f₀ : Fin 4 → J := ![g,h,p,q]
  have hf : Function.Injective f₀ := by
    intro i j he
    by_contra hn
    exact hFull.1 (Matrix.det_zero_of_column_eq (M := A.submatrix id f₀) hn
      (fun k => by change A k (f₀ i) = A k (f₀ j); rw [he]))
  let f : Fin 4 ↪ J := ⟨f₀,hf⟩
  have hne : g ≠ p := by
    intro he
    have hh : (0 : Fin 4) = 2 := hf he
    omega
  exact pairEndpoint_of_range A B f hFull.1 hFull.2 hne ⟨0,rfl⟩ ⟨2,rfl⟩

#print axioms pairEndpoint_of_range
#print axioms tripleEndpoint_exists
#print axioms pairedFull_first_third

end SerialFour
