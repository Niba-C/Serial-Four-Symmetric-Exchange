import SafeSerialFour.NormalizedRankCut
import SafeSerialFour.TightGram

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N E X : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E] [Fintype X]

/-- Exact rank from a coordinate support and a contained identity minor. -/
theorem rank_supported_identity (M : Matrix R X K) (I : Finset R)
    (f : ↥I → X)
    (hZero : ∀ i ∉ I, ∀ j, M i j = 0)
    (hIdentity : M.submatrix (Subtype.val : ↥I → R) f = (1 : Matrix ↥I ↥I K)) :
    M.rank = I.card := by
  classical
  have hlo := Matrix.rank_submatrix_le M (Subtype.val : ↥I → R) f
  rw [hIdentity,Matrix.rank_one,Fintype.card_coe] at hlo
  have hsup : Function.support M.row ⊆ (I : Set R) := by
    intro i hi
    by_contra hn
    apply hi
    funext j
    exact hZero i hn j
  exact Nat.le_antisymm (Matrix.rank_le_card_of_support_subset M I hsup) hlo

/-- In the normalized full label type with exactly one external label,
the separator produces a rank-tight cut of ALL labels, including that
external label on the column side. Both cut ranks are positive when the
external factors are bilateral. -/
theorem normalized_full_rank_cut
    (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R Unit K) (V : Matrix Unit R K)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ Unit),
      UsesExternal () f → ¬ CommonBasis A B U V f)
    (ha : ∃ i, U i () ≠ 0) (hb : ∃ j, V () j ≠ 0) :
    ∃ S : Finset ((R ⊕ N) ⊕ Unit),
      0 < (columnBlock (fullA A U) S).rank ∧
      0 < (rowBlock (fullB B V) (Finset.univ \ S)).rank ∧
      (columnBlock (fullA A U) S).rank +
        (rowBlock (fullB B V) (Finset.univ \ S)).rank = Fintype.card R := by
  classical
  obtain ⟨I,S,hiPos,hjPos,hI,hA,hB,hU,hV⟩ :=
    normalized_bilateral_separation A B U V () hNo ha hb
  let J := Finset.univ \ I
  let S' : Finset ((R ⊕ N) ⊕ Unit) := Finset.univ.filter
    (Sum.elim (fun d : R ⊕ N => d ∈ S) (fun _ : Unit => True))
  let T' := Finset.univ \ S'
  have hin (d : R ⊕ N) : Sum.inl d ∈ S' ↔ d ∈ S := by simp [S']
  have hext (u : Unit) : Sum.inr u ∈ S' := by simp [S']
  let M := columnBlock (fullA A U) S'
  let L := rowBlock (fullB B V) T'
  let f : ↥J → ↥S' := fun j =>
    ⟨Sum.inl (Sum.inl j.val),(hin _).mpr ((hI _).mpr (Finset.mem_sdiff.mp j.property).2)⟩
  let g : ↥I → ↥T' := fun i =>
    ⟨Sum.inl (Sum.inl i.val),Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun h => (hI _).mp ((hin _).mp h) i.property⟩⟩
  have hM : M.rank = J.card := by
    apply rank_supported_identity M J f
    · intro i hi d
      have hii : i ∈ I := by simpa [J] using hi
      change fullA A U i d.val = 0
      rcases hd : d.val with d' | u
      · exact hA d' ((hin _).mp (hd ▸ d.property)) i hii
      · cases u
        exact hU i hii
    · ext i j
      change fullA A U i.val (Sum.inl (Sum.inl j.val)) = (1 : Matrix ↥J ↥J K) i j
      rw [fullA_basis,Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp
      · have he : i.val ≠ j.val := fun eq => h (Subtype.ext eq)
        simp [h,he]
  have hL : L.rank = I.card := by
    rw [← Matrix.rank_transpose L]
    apply rank_supported_identity L.transpose I g
    · intro i hi d
      change fullB B V d.val i = 0
      rcases hd : d.val with d' | u
      · exact hB d' (fun hm => (Finset.mem_sdiff.mp d.property).2
          (hd.symm ▸ (hin _).mpr hm)) i hi
      · exact False.elim ((Finset.mem_sdiff.mp d.property).2 (hd.symm ▸ hext u))
    · ext i j
      change fullB B V (Sum.inl (Sum.inl j.val)) i.val = (1 : Matrix ↥I ↥I K) i j
      rw [fullB_basis,Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp
      · have he : j.val ≠ i.val := fun eq => h (Subtype.ext eq.symm)
        simp [h,he]
  refine ⟨S',?_,?_,?_⟩
  · change 0 < M.rank
    rw [hM]
    exact Finset.card_pos.mpr hjPos
  · change 0 < L.rank
    rw [hL]
    exact Finset.card_pos.mpr hiPos
  · change M.rank + L.rank = _
    rw [hM,hL]
    dsimp [J]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ I)

#print axioms rank_supported_identity
#print axioms normalized_full_rank_cut

end SafeSerialFour
