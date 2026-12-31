import SafeSerialFour.NormalizedFullCut

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N]

/-- Both sides of the near-tight separator may contain the forbidden
external label, because its column and row are already supported on
the two appropriate coordinate sides. The two cuts overlap exactly in
that one label and cover all labels. -/
theorem normalized_overlap_rank_cut
    (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R Unit K) (V : Matrix Unit R K)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ Unit),
      UsesExternal () f → ¬ CommonBasis A B U V f)
    (ha : ∃ i, U i () ≠ 0) (hb : ∃ j, V () j ≠ 0) :
    ∃ S T : Finset ((R ⊕ N) ⊕ Unit),
      S ∪ T = Finset.univ ∧ S ∩ T = {Sum.inr ()} ∧
      0 < (columnBlock (fullA A U) S).rank ∧
      0 < (rowBlock (fullB B V) T).rank ∧
      (columnBlock (fullA A U) S).rank +
        (rowBlock (fullB B V) T).rank = Fintype.card R := by
  classical
  obtain ⟨I,S,hiPos,hjPos,hI,hA,hB,hU,hV⟩ :=
    normalized_bilateral_separation A B U V () hNo ha hb
  let J := Finset.univ \ I
  let S' : Finset ((R ⊕ N) ⊕ Unit) := Finset.univ.filter
    (Sum.elim (fun d : R ⊕ N => d ∈ S) (fun _ : Unit => True))
  let T' : Finset ((R ⊕ N) ⊕ Unit) := Finset.univ.filter
    (Sum.elim (fun d : R ⊕ N => d ∉ S) (fun _ : Unit => True))
  have hin (d : R ⊕ N) : Sum.inl d ∈ S' ↔ d ∈ S := by simp [S']
  have hout (d : R ⊕ N) : Sum.inl d ∈ T' ↔ d ∉ S := by simp [T']
  have hextS (u : Unit) : Sum.inr u ∈ S' := by simp [S']
  have hextT (u : Unit) : Sum.inr u ∈ T' := by simp [T']
  let M := columnBlock (fullA A U) S'
  let L := rowBlock (fullB B V) T'
  let f : ↥J → ↥S' := fun j =>
    ⟨Sum.inl (Sum.inl j.val),(hin _).mpr ((hI _).mpr (Finset.mem_sdiff.mp j.property).2)⟩
  let g : ↥I → ↥T' := fun i =>
    ⟨Sum.inl (Sum.inl i.val),(hout _).mpr (fun h => (hI _).mp h i.property)⟩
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
      · exact hB d' ((hout _).mp (hd ▸ d.property)) i hi
      · cases u
        exact hV i hi
    · ext i j
      change fullB B V (Sum.inl (Sum.inl j.val)) i.val = (1 : Matrix ↥I ↥I K) i j
      rw [fullB_basis,Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp
      · have he : j.val ≠ i.val := fun eq => h (Subtype.ext eq.symm)
        simp [h,he]
  refine ⟨S',T',?_,?_,?_,?_,?_⟩
  · ext d
    cases d with
    | inl r =>
      simp only [Finset.mem_union,hin,hout,Finset.mem_univ,iff_true]
      exact em _
    | inr u => simp [hextS u]
  · ext d
    cases d with
    | inl r => simp [hin,hout]
    | inr u =>
      cases u
      simp [hextS (),hextT ()]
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

#print axioms normalized_overlap_rank_cut

end SafeSerialFour
