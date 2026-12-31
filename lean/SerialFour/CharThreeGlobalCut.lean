import SerialFour.CharThreeScalar
import SerialFour.TightGram
import SerialFour.BilateralUsable

open Matrix
open scoped BigOperators
namespace SerialFour
open MatroidGap
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

private theorem rank_one_col_proportional {X : Type} [Fintype X] [DecidableEq X]
    (M : Matrix (Fin 4) X K) (hRank : M.rank=1)
    (g d : X) (hg : ∃ i,M i g≠0) :
    ∃ c : K,∀ i,M i d=c*M i g := by
  obtain ⟨r,hr⟩ := hg
  refine ⟨M r d/M r g,fun i=>?_⟩
  let N : Matrix (Fin 2) (Fin 2) K := M.submatrix (![r,i] : Fin 2→Fin 4) ![g,d]
  have hdet : N.det=0 := by
    by_contra hn
    have hLow := Matrix.rank_submatrix_le M (![r,i] : Fin 2→Fin 4) ![g,d]
    change N.rank ≤ M.rank at hLow
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin,hRank] at hLow
    omega
  rw [Matrix.det_fin_two] at hdet
  change M r g*M i d-M r d*M i g=0 at hdet
  field_simp [hr]
  linear_combination hdet

private theorem gram_nonzero_trace_has_column
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (ht : (B*A) g g≠0) : ∃ i,A i g≠0 := by
  by_contra hn
  push_neg at hn
  apply ht
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_zero _ (fun i=>by simp [hn i])

private theorem gram_nonzero_trace_has_row
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (ht : (B*A) g g≠0) : ∃ i,B g i≠0 := by
  by_contra hn
  push_neg at hn
  apply ht
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_zero _ (fun i=>by simp [hn i])

private theorem gram_column_proportional_pair_zero
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g d : J) (c : K) (hc : ∀ i,A i d=c*A i g) :
    pairTerm (B*A) g d=0 := by
  have he (e : J) : (B*A) e d = c*(B*A) e g := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i]
    ring
  rw [pairTerm,he g,he d]
  ring

private theorem gram_row_proportional_pair_zero
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g d : J) (c : K) (hc : ∀ i,B d i=c*B g i) :
    pairTerm (B*A) g d=0 := by
  have he (e : J) : (B*A) d e = c*(B*A) g e := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc i]
    ring
  rw [pairTerm,he g,he d]
  ring

/-- Characteristic 3: nontrivial tight cuts put all traced donors on a
one-dimensional side. Actual mixed partners rule that out. This is
deliberately conditional on recovered partner existence, NOT on a
nonvanishing sum 3*t. -/
theorem gram_tight_cut_trivial_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hPair : ∀ g h : J,(B*A) g g≠0→(B*A) h h≠0→pairTerm (B*A) g h=0)
    (hPartner : ∀ g : J,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
    (S : Finset J)
    (hRank : (columnBlock A S).rank+(rowBlock B (Finset.univ\S)).rank=4) :
    columnBlock A S=0 ∨ rowBlock B (Finset.univ\S)=0 := by
  classical
  let T := Finset.univ\S
  let A₁ := columnBlock A S
  let B₁ := rowBlock B S
  let A₂ := columnBlock A T
  let B₂ := rowBlock B T
  have hSum : A₁*B₁+A₂*B₂=1 := (partial_product_split A B S).trans hAB
  have hRank' : A₁.rank+B₂.rank=Fintype.card (Fin 4) := by simpa using hRank
  have hBound : A₁.rank≤4 := by
    change A₁.rank+B₂.rank=4 at hRank'
    omega
  have hz := tight_cross_zero A₁ B₁ A₂ B₂ hSum hRank'
  have hCut (g : J) (hg : g∈S) (h : J) (hh : h∈T) : (B*A) h g=0 := by
    have he := congrArg (fun M : Matrix ↥T ↥S K=>M ⟨h,hh⟩ ⟨g,hg⟩) hz
    exact he
  have hTrace := tight_partial_trace A₁ B₁ A₂ B₂ hSum hRank'
  by_cases hex : ∃ g∈S,(B*A) g g≠0
  · obtain ⟨g,hg,hgn⟩ := hex
    have hT : ∀ h∈T,(B*A) h h=0 := by
      intro h hh
      by_contra hn
      have he := hPair g h hgn hn
      rw [pairTerm,hCut g hg h hh,mul_zero,sub_zero] at he
      exact mul_ne_zero hgn hn he
    have hZ : (A₂*B₂).trace=0 := by
      rw [show (A₂*B₂).trace=∑ j∈T,(B*A) j j from partial_trace A B T]
      exact Finset.sum_eq_zero hT
    have ht4 : (A₁.rank:K)=4 := by
      rw [←hTrace]
      have he := congrArg Matrix.trace hSum
      rw [Matrix.trace_add,hZ,add_zero,Matrix.trace_one] at he
      simpa using he
    rcases (CharThree.cast_four_rank_le_four (K:=K) hBound).mp ht4 with hOne|hFour
    · exfalso
      obtain ⟨d,hd⟩ := hPartner g hgn
      have hdn : (B*A) d d=0 := by
        by_contra hn
        exact hd (hPair g d hgn hn)
      have hdS : d∈S := by
        by_contra hn
        have hdT : d∈T := by simp [T,hn]
        apply hd
        simp [pairTerm,hdn,hCut g hg d hdT]
      let gS : ↥S := ⟨g,hg⟩
      let dS : ↥S := ⟨d,hdS⟩
      obtain ⟨c,hc⟩ := rank_one_col_proportional A₁ (by exact hOne)
        gS dS (gram_nonzero_trace_has_column A B g hgn)
      exact hd (gram_column_proportional_pair_zero A B g d c hc)
    · right
      have hr0 : B₂.rank=0 := by
        change A₁.rank+B₂.rank=4 at hRank'
        omega
      exact matrix_eq_zero_of_rank_zero _ hr0
  · have ht0 : (A₁.rank:K)=0 := by
      rw [←hTrace,show (A₁*B₁).trace=∑ j∈S,(B*A) j j from partial_trace A B S]
      apply Finset.sum_eq_zero
      intro j hj
      by_contra hn
      exact hex ⟨j,hj,hn⟩
    rcases (CharThree.cast_zero_rank_le_four (K:=K) hBound).mp ht0 with hZero|hThree
    · left
      exact matrix_eq_zero_of_rank_zero _ hZero
    · exfalso
      have hr1 : B₂.rank=1 := by
        change A₁.rank+B₂.rank=4 at hRank'
        omega
      have hN : ∃ g : J,(B*A) g g≠0 := by
        by_contra hn
        push_neg at hn
        have he : (B*A).trace=0 := Finset.sum_eq_zero (fun d _=>hn d)
        rw [gram_trace A B hAB] at he
        exact CharThree.four_ne he
      obtain ⟨g,hgn⟩ := hN
      have hgT : g∈T := by
        have hgS : g∉S := fun h=>hex ⟨g,h,hgn⟩
        simp [T,hgS]
      obtain ⟨d,hd⟩ := hPartner g hgn
      have hdn : (B*A) d d=0 := by
        by_contra hn
        exact hd (hPair g d hgn hn)
      have hdT : d∈T := by
        by_contra hn
        have hdS : d∈S := by simpa [T] using hn
        apply hd
        simp [pairTerm,hdn,hCut d hdS g hgT]
      let gT : ↥T := ⟨g,hgT⟩
      let dT : ↥T := ⟨d,hdT⟩
      obtain ⟨c,hc⟩ := rank_one_col_proportional B₂.transpose
        (by rw [Matrix.rank_transpose]; exact hr1) gT dT
        (gram_nonzero_trace_has_row A B g hgn)
      exact hd (gram_row_proportional_pair_zero A B g d c hc)

/-- The split-label argument now uses recovered characteristic-three
partner existence, not the false nonzero 3*trace condition. -/
theorem split_gram_bilateral_usable_charThree [CharP K 3]
    {N : Type} [Fintype N] [DecidableEq N]
    (A : Matrix (Fin 4) (SplitLabels (Fin 4) N) K)
    (B : Matrix (SplitLabels (Fin 4) N) (Fin 4) K)
    (hAB : A*B=1)
    (hPair : ∀ g h,(B*A) g g≠0→(B*A) h h≠0→pairTerm (B*A) g h=0)
    (hPartner : ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
    (hA : (A.submatrix id (refLabel (N:=N))).det≠0)
    (hB : (B.submatrix (refLabel (N:=N)) id).det≠0)
    (ha : ∃ i,A i (Sum.inr ())≠0) (hb : ∃ j,B (Sum.inr ()) j≠0) :
    ∃ f : Fin 4↪SplitLabels (Fin 4) N, UsesExternal () f ∧ rawPaired A B f := by
  classical
  by_contra hn
  have hNo : ∀ f : Fin 4↪SplitLabels (Fin 4) N,
      UsesExternal () f→¬rawPaired A B f :=
    fun f hf hp=>hn ⟨f,hf,hp⟩
  obtain ⟨S,hPosA,hPosB,hRank⟩ := raw_forbidden_rank_cut A B hA hB hNo ha hb
  have hRank' : (columnBlock A S).rank+(rowBlock B (Finset.univ\S)).rank=4 := by
    simpa using hRank
  rcases gram_tight_cut_trivial_charThree A B hAB hPair hPartner S hRank' with h|h
  · rw [h,Matrix.rank_zero] at hPosA
    omega
  · rw [h,Matrix.rank_zero] at hPosB
    omega

/-- Original-label usability, retaining literal matrix and donor semantics. -/
theorem gram_bilateral_usable_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hPair : ∀ g h,(B*A) g g≠0→(B*A) h h≠0→pairTerm (B*A) g h=0)
    (hPartner : ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
    (e : J) (ha : ∃ i,A i e≠0) (hb : ∃ j,B e j≠0) :
    ∃ f : Fin 4↪J,(A.submatrix id f).det≠0 ∧
      (B.submatrix f id).det≠0 ∧ e∈Set.range f := by
  classical
  obtain ⟨f,hA,hB⟩ := common_minor_of_det_mul_ne_zero A B
    (by rw [hAB,Matrix.det_one]; exact one_ne_zero)
  by_cases he : e∈Set.range f
  · exact ⟨f,hA,hB,he⟩
  let q := splitChart f e he
  let A' := A.submatrix id q
  let B' := B.submatrix q id
  have hAB' : A'*B'=1 := by
    have h := Matrix.submatrix_mul A B id q id q.bijective
    exact h.symm.trans (by rw [hAB];rfl)
  have hBA' : B'*A'=(B*A).submatrix q q :=
    (Matrix.submatrix_mul B A q id q Function.bijective_id).symm
  have hPair' : ∀ g h,(B'*A') g g≠0→(B'*A') h h≠0→pairTerm (B'*A') g h=0 := by
    intro g h hg hh
    rw [hBA'] at hg hh ⊢
    exact hPair (q g) (q h) hg hh
  have hPartner' : ∀ g,(B'*A') g g≠0→∃ d,pairTerm (B'*A') g d≠0 := by
    intro g hg
    rw [hBA'] at hg
    obtain ⟨d,hd⟩ := hPartner (q g) hg
    obtain ⟨j,rfl⟩ := q.surjective d
    refine ⟨j,?_⟩
    rw [hBA']
    exact hd
  have hA' : (A'.submatrix id (refLabel (N:=OtherLabels f e))).det≠0 := hA
  have hB' : (B'.submatrix (refLabel (N:=OtherLabels f e)) id).det≠0 := hB
  have ha' : ∃ i,A' i (Sum.inr ())≠0 := ha
  have hb' : ∃ j,B' (Sum.inr ()) j≠0 := hb
  obtain ⟨g,huse,hg⟩ := split_gram_bilateral_usable_charThree A' B' hAB'
    hPair' hPartner' hA' hB' ha' hb'
  obtain ⟨r,hr,_⟩ := huse
  refine ⟨g.trans q.toEmbedding,hg.1,hg.2,?_⟩
  exact ⟨r,by change q (g r)=e;rw [hr];rfl⟩

end
end SerialFour
#print axioms SerialFour.gram_tight_cut_trivial_charThree
#print axioms SerialFour.gram_bilateral_usable_charThree
