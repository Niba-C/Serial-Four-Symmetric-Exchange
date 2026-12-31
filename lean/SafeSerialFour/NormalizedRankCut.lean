import SafeSerialFour.NormalizedSeparation
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N E : Type} [Field K] [Fintype R] [DecidableEq R]
    [Fintype N] [DecidableEq N]

noncomputable section

def realColumn (A : Matrix R N K) (U : Matrix R E K)
    (S : Finset (R ⊕ N)) : Matrix R ↥S K :=
  (fullA A U).submatrix id (fun d => Sum.inl d.val)

def realRow (B : Matrix N R K) (V : Matrix E R K)
    (T : Finset (R ⊕ N)) : Matrix ↥T R K :=
  (fullB B V).submatrix (fun d => Sum.inl d.val) id

/-- Basis columns saturate the complementary coordinate support. -/
theorem rank_columns_separator (A : Matrix R N K) (U : Matrix R E K)
    (I : Finset R) (S : Finset (R ⊕ N))
    (hb : ∀ i : R, Sum.inl i ∈ S ↔ i ∉ I)
    (hA : ∀ d ∈ S, ∀ i ∈ I, fullA A U i (Sum.inl d) = 0) :
    (realColumn A U S).rank = (Finset.univ \ I).card := by
  classical
  let J := Finset.univ \ I
  let M := realColumn A U S
  let f : ↥J → ↥S := fun i =>
    ⟨Sum.inl i.val,(hb i.val).mpr (Finset.mem_sdiff.mp i.property).2⟩
  have hIdentity : M.submatrix (Subtype.val : ↥J → R) f = 1 := by
    ext i j
    change fullA A U i.val (Sum.inl (Sum.inl j.val)) = (1 : Matrix ↥J ↥J K) i j
    rw [fullA_basis,Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simp [hne,he]
  have hlo : J.card ≤ M.rank := by
    have h := Matrix.rank_submatrix_le M (Subtype.val : ↥J → R) f
    rw [hIdentity,Matrix.rank_one,Fintype.card_coe] at h
    exact h
  let C : Matrix R ↥J K := (1 : Matrix R R K).submatrix id Subtype.val
  let D : Matrix ↥J ↥S K := M.submatrix Subtype.val id
  have hCD : C * D = M := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ J
    · let ii : ↥J := ⟨i,hi⟩
      rw [Finset.sum_eq_single ii]
      · change (1 : Matrix R R K) i i * M i j = M i j
        simp
      · intro k _ hk
        have hne : i ≠ k.val := fun h => hk (Subtype.ext h.symm)
        change (1 : Matrix R R K) i k.val * M k.val j = 0
        simp [Matrix.one_apply,hne]
      · simp
    · have hii : i ∈ I := by simpa [J] using hi
      have hz : M i j = 0 := hA j.val j.property i hii
      rw [hz]
      apply Finset.sum_eq_zero
      intro k _
      have hne : i ≠ k.val := fun h => hi (h.symm ▸ k.property)
      change (1 : Matrix R R K) i k.val * M k.val j = 0
      simp [Matrix.one_apply,hne]
  have hhi := (Matrix.rank_mul_le_left C D).trans (Matrix.rank_le_card_width C)
  rw [hCD,Fintype.card_coe] at hhi
  exact Nat.le_antisymm hhi hlo

/-- Basis rows saturate the reached coordinate support. -/
theorem rank_rows_separator (B : Matrix N R K) (V : Matrix E R K)
    (I : Finset R) (S : Finset (R ⊕ N))
    (hb : ∀ i : R, Sum.inl i ∈ S ↔ i ∉ I)
    (hB : ∀ d ∉ S, ∀ i ∉ I, fullB B V (Sum.inl d) i = 0) :
    (realRow B V (Finset.univ \ S)).rank = I.card := by
  classical
  let T := Finset.univ \ S
  let M := realRow B V T
  let f : ↥I → ↥T := fun i =>
    ⟨Sum.inl i.val,Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun h => (hb i.val).mp h i.property⟩⟩
  have hIdentity : M.submatrix f (Subtype.val : ↥I → R) = 1 := by
    ext i j
    change fullB B V (Sum.inl (Sum.inl i.val)) j.val = (1 : Matrix ↥I ↥I K) i j
    rw [fullB_basis,Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simp [hne,he]
  have hlo : I.card ≤ M.rank := by
    have h := Matrix.rank_submatrix_le M f (Subtype.val : ↥I → R)
    rw [hIdentity,Matrix.rank_one,Fintype.card_coe] at h
    exact h
  let C : Matrix ↥T ↥I K := M.submatrix id Subtype.val
  let D : Matrix ↥I R K := (1 : Matrix R R K).submatrix Subtype.val id
  have hCD : C * D = M := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ I
    · let jj : ↥I := ⟨j,hj⟩
      rw [Finset.sum_eq_single jj]
      · change M i j * (1 : Matrix R R K) j j = M i j
        simp
      · intro k _ hk
        have hne : k.val ≠ j := fun h => hk (Subtype.ext h)
        change M i k.val * (1 : Matrix R R K) k.val j = 0
        simp [Matrix.one_apply,hne]
      · simp
    · have hz : M i j = 0 := hB i.val (Finset.mem_sdiff.mp i.property).2 j hj
      rw [hz]
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val ≠ j := fun h => hj (h ▸ k.property)
      change M i k.val * (1 : Matrix R R K) k.val j = 0
      simp [Matrix.one_apply,hne]
  have hhi := (Matrix.rank_mul_le_left C D).trans (Matrix.rank_le_card_width C)
  rw [hCD,Fintype.card_coe] at hhi
  exact Nat.le_antisymm hhi hlo

/-- Literal rank-tight cut in a normalized chart. The separator includes the
column and row of the forbidden external label on their respective sides. -/
theorem normalized_rank_tight_cut (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      UsesExternal e f → ¬ CommonBasis A B U V f) :
    ∃ I : Finset R, ∃ S : Finset (R ⊕ N),
      (realColumn A U S).rank = (Finset.univ \ I).card ∧
      (realRow B V (Finset.univ \ S)).rank = I.card ∧
      (realColumn A U S).rank + (realRow B V (Finset.univ \ S)).rank =
        Fintype.card R ∧
      (∀ i ∈ I, U i e = 0) ∧ (∀ i ∉ I, V e i = 0) := by
  classical
  obtain ⟨I,S,hb,hA,hB,hU,hV⟩ := normalized_separation A B U V e hNo
  have ha := rank_columns_separator A U I S hb hA
  have hh := rank_rows_separator B V I S hb hB
  refine ⟨I,S,ha,hh,?_,hU,hV⟩
  rw [ha,hh,Finset.card_sdiff_of_subset (Finset.subset_univ I),Finset.card_univ]
  exact Nat.sub_add_cancel (Finset.card_le_univ I)

#print axioms rank_columns_separator
#print axioms rank_rows_separator
#print axioms normalized_rank_tight_cut

end
end SafeSerialFour
