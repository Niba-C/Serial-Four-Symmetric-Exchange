import SafeSerialFour.PairViable

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def basisFilter (f : Fin 4 ↪ J) (S : Finset J) : Finset (Fin 4) := Finset.univ.filter (fun i=>f i∈S)

@[simp] theorem mem_basisFilter {f : Fin 4 ↪ J} {S : Finset J} {i : Fin 4} :
    i∈basisFilter f S ↔ f i∈S := by simp [basisFilter]

def colSpan (A : Matrix (Fin 4) J K) (S : Finset J) : Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (columnBlock A S).col)

def rowSpan (B : Matrix J (Fin 4) K) (T : Finset J) : Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (rowBlock B T).row)

def basisColSpan (A : Matrix (Fin 4) J K) (f : Fin 4 ↪ J) (S : Finset J) :
    Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (fun i : ↥(basisFilter f S) => fun k => A k (f i.val)))

def basisRowSpan (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J) (T : Finset J) :
    Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (fun i : ↥(basisFilter f T) => fun k => B (f i.val) k))

theorem basisColSpan_le (A : Matrix (Fin 4) J K) (f : Fin 4 ↪ J) (S : Finset J) :
    basisColSpan A f S ≤ colSpan A S := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨f i.val,mem_basisFilter.mp i.property⟩,rfl⟩

theorem basisRowSpan_le (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J) (T : Finset J) :
    basisRowSpan B f T ≤ rowSpan B T := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨f i.val,mem_basisFilter.mp i.property⟩,rfl⟩

theorem finrank_basisColSpan (A : Matrix (Fin 4) J K) (f : Fin 4 ↪ J) (S : Finset J)
    (hA : (A.submatrix id f).det≠0) :
    Module.finrank K (basisColSpan A f S) = (basisFilter f S).card := by
  have hl := (Matrix.linearIndependent_cols_of_det_ne_zero hA).comp
    (Subtype.val : ↥(basisFilter f S)→Fin 4) Subtype.val_injective
  unfold basisColSpan
  rw [finrank_span_eq_card (by exact hl), Fintype.card_coe]

theorem finrank_basisRowSpan (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J) (T : Finset J)
    (hB : (B.submatrix f id).det≠0) :
    Module.finrank K (basisRowSpan B f T) = (basisFilter f T).card := by
  have hl := (Matrix.linearIndependent_rows_of_det_ne_zero hB).comp
    (Subtype.val : ↥(basisFilter f T)→Fin 4) Subtype.val_injective
  unfold basisRowSpan
  rw [finrank_span_eq_card (by exact hl), Fintype.card_coe]

/-- A full endpoint meeting exactly one label of the overlap of a near-tight
cut saturates both cut spans, so both ranks equal the corresponding counts. -/
theorem near_tight_basis_saturation (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (S T : Finset J) (hST : S∪T=Finset.univ) {g h : J}
    (hInter : S∩T={g,h}) {d : Fin 4} (hd : f d=g) (hAbsent : h∉Set.range f)
    (hRank : (columnBlock A S).rank+(rowBlock B T).rank=5) :
    (basisFilter f S).card=(columnBlock A S).rank ∧
      (basisFilter f T).card=(rowBlock B T).rank ∧
      basisColSpan A f S=colSpan A S ∧ basisRowSpan B f T=rowSpan B T := by
  let I := basisFilter f S
  let L := basisFilter f T
  have hIL : I∪L=Finset.univ := by
    ext i
    simp only [I,L,Finset.mem_union,mem_basisFilter,Finset.mem_univ,iff_true]
    have hi : f i ∈ S∪T := by rw [hST]; simp
    exact Finset.mem_union.mp hi
  have hIn : I∩L={d} := by
    ext i
    simp only [I,L,Finset.mem_inter,mem_basisFilter,Finset.mem_singleton]
    constructor
    · intro hi
      have hMem : f i∈S∩T := Finset.mem_inter.mpr hi
      rw [hInter] at hMem
      rcases Finset.mem_insert.mp hMem with H|H
      · exact f.injective (H.trans hd.symm)
      · exact False.elim (hAbsent ⟨i,Finset.mem_singleton.mp H⟩)
    · intro hi
      subst i
      have hMem : f d ∈ S∩T := by rw [hInter,hd]; simp
      exact Finset.mem_inter.mp hMem
  have hcard : I.card+L.card=5 := by
    have h := Finset.card_union_add_card_inter I L
    rw [hIL,hIn,Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at h
    omega
  have hcl := Submodule.finrank_mono (basisColSpan_le A f S)
  rw [finrank_basisColSpan A f S hA] at hcl
  have hrl := Submodule.finrank_mono (basisRowSpan_le B f T)
  rw [finrank_basisRowSpan B f T hB] at hrl
  have hcolRank : (columnBlock A S).rank=Module.finrank K (colSpan A S) :=
    Matrix.rank_eq_finrank_span_cols _
  have hrowRank : (rowBlock B T).rank=Module.finrank K (rowSpan B T) :=
    Matrix.rank_eq_finrank_span_row _
  rw [←hcolRank] at hcl
  rw [←hrowRank] at hrl
  change I.card ≤ (columnBlock A S).rank at hcl
  change L.card ≤ (rowBlock B T).rank at hrl
  have hIc : I.card=(columnBlock A S).rank := by omega
  have hLc : L.card=(rowBlock B T).rank := by omega
  refine ⟨hIc,hLc,?_,?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq (basisColSpan_le A f S)
    rw [finrank_basisColSpan A f S hA,←hcolRank]
    exact hIc
  · apply Submodule.eq_of_le_of_finrank_eq (basisRowSpan_le B f T)
    rw [finrank_basisRowSpan B f T hB,←hrowRank]
    exact hLc

end
end SafeSerialFour

#print axioms SafeSerialFour.near_tight_basis_saturation
