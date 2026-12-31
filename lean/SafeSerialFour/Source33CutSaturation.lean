import SafeSerialFour.Source33KindSFinish
import SafeSerialFour.OverlapRange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.Source33
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def cutIndices (f : Fin 4 ↪ J) (S : Finset J) : Finset (Fin 4) :=
  Finset.univ.filter (fun i=>f i ∈ S)

theorem mem_cutIndices (f : Fin 4 ↪ J) (S : Finset J) (i : Fin 4) :
    i ∈ cutIndices f S ↔ f i ∈ S := by simp [cutIndices]

theorem column_rank_of_full_subset (A : Matrix (Fin 4) J K) (f : Fin 4 ↪ J)
    (hA : (A.submatrix id f).det≠0) (S : Finset J) :
    (cutIndices f S).card ≤ (columnBlock A S).rank := by
  let I := cutIndices f S
  let D := A.submatrix id (fun i : ↥I => f i.val)
  have hLI : LinearIndependent K D.transpose.row := by
    have he := Matrix.linearIndependent_cols_of_det_ne_zero hA
    exact he.comp (fun i : ↥I => i.val) Subtype.val_injective
  have hR : D.rank=I.card := by rw [← Matrix.rank_transpose, hLI.rank_matrix,Fintype.card_coe]
  let j : ↥I → ↥S := fun i => ⟨f i.val,(mem_cutIndices f S i.val).mp i.property⟩
  have hSub := Matrix.rank_submatrix_le (columnBlock A S) id j
  change D.rank ≤ (columnBlock A S).rank at hSub
  rw [hR] at hSub
  exact hSub

theorem row_rank_of_full_subset (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J)
    (hB : (B.submatrix f id).det≠0) (T : Finset J) :
    (cutIndices f T).card ≤ (rowBlock B T).rank := by
  have he := column_rank_of_full_subset B.transpose f (by
    change ((B.submatrix f id).transpose).det≠0
    rwa [Matrix.det_transpose]) T
  change (cutIndices f T).card ≤ (rowBlock B T).transpose.rank at he
  rwa [Matrix.rank_transpose] at he

/-- Every actual full basis containing g but not q saturates both
ranks of an overlapping cut S,T of total rank five. -/
theorem overlap_cut_saturation (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    {g q : J} (hg : g ∈ Set.range f) (hq : q ∉ Set.range f)
    (S T : Finset J) (hcover : S∪T=Finset.univ) (hoverlap : S∩T={g,q})
    (hRank : (columnBlock A S).rank+(rowBlock B T).rank=5) :
    (cutIndices f S).card=(columnBlock A S).rank ∧
      (cutIndices f T).card=(rowBlock B T).rank := by
  classical
  obtain ⟨r,hr⟩ := hg
  have hU : cutIndices f S ∪ cutIndices f T=Finset.univ := by
    ext i
    simp only [Finset.mem_union,mem_cutIndices,Finset.mem_univ,iff_true]
    have hh : f i ∈ S∪T := by rw [hcover]; simp
    exact Finset.mem_union.mp hh
  have hI : cutIndices f S ∩ cutIndices f T={r} := by
    ext i
    simp only [Finset.mem_inter,mem_cutIndices,Finset.mem_singleton]
    rw [←Finset.mem_inter,hoverlap]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (he|he)
      · exact f.injective (he.trans hr.symm)
      · exact False.elim (hq ⟨i,he⟩)
    · intro he
      exact Or.inl (he ▸ hr)
  have hs := Finset.card_union_add_card_inter (cutIndices f S) (cutIndices f T)
  rw [hU,hI,Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hs
  have ha := column_rank_of_full_subset A f hA S
  have hb := row_rank_of_full_subset B f hB T
  omega

/-- Row-space saturation allows a linear functional tested on the
selected T rows of a full endpoint to vanish on every row in T. -/
theorem saturated_row_test (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J)
    (hB : (B.submatrix f id).det≠0) (T : Finset J)
    (hSat : (cutIndices f T).card=(rowBlock B T).rank)
    (L : (Fin 4 → K) →ₗ[K] K)
    (hTest : ∀ i, f i∈T → L (fun k=>B (f i) k)=0) :
    ∀ d∈T, L (fun k=>B d k)=0 := by
  classical
  let I := cutIndices f T
  let D : Matrix ↥I (Fin 4) K := B.submatrix (fun i : ↥I => f i.val) id
  have hLI : LinearIndependent K D.row := by
    exact (Matrix.linearIndependent_rows_of_det_ne_zero hB).comp
      (fun i : ↥I => i.val) Subtype.val_injective
  have hRank : D.rank=(rowBlock B T).rank := by
    rw [hLI.rank_matrix,Fintype.card_coe]
    exact hSat
  let M := Submodule.span K (Set.range D.row)
  let N := Submodule.span K (Set.range (rowBlock B T).row)
  have hle : M≤N := by
    apply Submodule.span_mono
    intro x hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨⟨f i.val,(mem_cutIndices f T i.val).mp i.property⟩,rfl⟩
  have hEq : M=N := Submodule.eq_of_le_of_finrank_le hle (by
    change Module.finrank K N ≤ Module.finrank K M
    rw [←Matrix.rank_eq_finrank_span_row,←Matrix.rank_eq_finrank_span_row]
    exact hRank.ge)
  have hK : M≤LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hTest i.val ((mem_cutIndices f T i.val).mp i.property)
  rw [hEq] at hK
  intro d hd
  exact hK (Submodule.subset_span ⟨⟨d,hd⟩,rfl⟩)

def dotTest (w : Fin 4 → K) : (Fin 4 → K) →ₗ[K] K where
  toFun v := ∑ i,v i*w i
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_eq_mul,mul_assoc,Finset.mul_sum]

#print axioms overlap_cut_saturation
#print axioms saturated_row_test
end
end SafeSerialFour.Source33
