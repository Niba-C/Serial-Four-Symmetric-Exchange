import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoublePlanePartition

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

theorem activeTriple_transpose (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (h:AllActiveTripleZero A B) : AllActiveTripleZero B.transpose A.transpose := by
  intro g k l hg hk hl
  have convert (d:J) (hd:IsActive B.transpose A.transpose d) : IsActive A B d := by
    obtain ⟨i,hi,hj⟩:=hd
    exact ⟨i,hj,hi⟩
  have hz:=h g k l (convert g hg) (convert k hk) (convert l hl)
  rw [←Matrix.transpose_mul]
  rw [←tripleTerm_det] at hz
  rw [←tripleTerm_det]
  have he : ((B*A).transpose.submatrix (![g,k,l]:Fin 3→J) ![g,k,l]) =
      ((B*A).submatrix (![g,k,l]:Fin 3→J) ![g,k,l]).transpose := by
    ext i j
    rfl
  rwa [he,Matrix.det_transpose]

theorem active_pair_colPlane [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hRank:Module.finrank K (colSpace A B)=2)
    {g h:J} (hg:IsActive A B g) (hh:IsActive A B h)
    (hInd:¬∃ c:K,∀ i,A i h=c*A i g) :
    pairPlane (fun i=>A i g) (fun i=>A i h)=colSpace A B := by
  apply Submodule.eq_of_le_of_finrank_eq (pairPlane_le _ _ _ (col_mem A B hg) (col_mem A B hh))
  rw [pairPlane_finrank _ _ (col_ne_zero_of_minimum A B hMin g) hInd,hRank]

theorem noPureColPlane [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    (hRank:Module.finrank K (colSpace A B)=2) : NoPurePlane (colSpace A B) := by
  intro v hv i hi
  by_contra hn
  push_neg at hn
  apply col_no_basisVec A B hMin hN1 hRank i
  have he : basisVec (K:=K) i = (v i)⁻¹ • v := by
    funext j
    by_cases hj:j=i
    · subst j
      simp [basisVec,hi]
    · simp [basisVec,hj,hn j hj]
  rw [he]
  exact Submodule.smul_mem _ _ hv

/-- When both active factor spaces have rank two, the two possible
near-tight cuts of an absent independent pair are prohibited by the
same actual low-column lemma, in the frame or its transpose. -/
theorem independent_pair_viable_22 [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    (hTriple:AllActiveTripleZero A B)
    (hRankA:Module.finrank K (colSpace A B)=2)
    (hRankB:Module.finrank K (rowSpace A B)=2)
    {g h:J} (hg:IsActive A B g) (hh:IsActive A B h)
    (hIndA:¬∃ c:K,∀ i,A i h=c*A i g)
    (hIndB:¬∃ c:K,∀ i,B h i=c*B g i) :
    PairViable A B g h := by
  by_contra hn
  obtain ⟨S,T,hST,hInter,hSle,hTle,hSum⟩:=minimum_absent_pair_near_tight A B hMin g h hIndA hIndB
    (fun f hg hh he=>hn ⟨f,he.1,he.2,hg,hh⟩)
  have hgS:g∈S:=(Finset.mem_inter.mp (by rw [hInter];simp)).1
  have hhS:h∈S:=(Finset.mem_inter.mp (by rw [hInter];simp)).1
  have hgT:g∈T:=(Finset.mem_inter.mp (by rw [hInter];simp)).2
  have hhT:h∈T:=(Finset.mem_inter.mp (by rw [hInter];simp)).2
  by_cases hs:(columnBlock A S).rank=2
  · have ht:(rowBlock B T).rank=3:=by omega
    have hEq:=active_pair_colPlane A B hMin hRankA hg hh hIndA
    apply lowColumn_cut_impossible A B hMin (hN1.noO A B) hTriple hg hh hIndA
      (fun n hn=>hEq.symm ▸ col_mem A B hn)
      (hEq.symm ▸ noPureColPlane A B hMin hN1 hRankA) S T hST hgS hhS hgT hs ht
  · have hs':(rowBlock A.transpose S).rank=3:=by
      change (columnBlock A S).transpose.rank=3
      rw [Matrix.rank_transpose]
      omega
    have ht':(columnBlock B.transpose T).rank=2:=by
      change (rowBlock B T).transpose.rank=2
      rw [Matrix.rank_transpose]
      omega
    have hRank':Module.finrank K (colSpace B.transpose A.transpose)=2:=by rwa [colSpace_transpose]
    have hMin':=minimum_transpose A B hMin
    have hN1':=N1Frame_transpose A B hN1
    have trAct (d:J) (hd:IsActive A B d) : IsActive B.transpose A.transpose d := by
      obtain ⟨i,hi,hj⟩:=hd
      exact ⟨i,hj,hi⟩
    have hEq:=active_pair_colPlane B.transpose A.transpose hMin' hRank' (trAct g hg) (trAct h hh) hIndB
    exact lowColumn_cut_impossible B.transpose A.transpose hMin' (hN1'.noO _ _) (activeTriple_transpose A B hTriple)
      (trAct g hg) (trAct h hh) hIndB
      (fun n hn=>hEq.symm ▸ col_mem _ _ hn)
      (hEq.symm ▸ noPureColPlane _ _ hMin' hN1' hRank')
      T S (by rw [Finset.union_comm,hST]) hgT hhT hgS ht' hs'

end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.independent_pair_viable_22
