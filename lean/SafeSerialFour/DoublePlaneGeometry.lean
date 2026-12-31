import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoublePlaneViable

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

/-- Explicit support, requiring both indicated entries to be nonzero. -/
structure TwoSupport (x:Fin 4→K) (i j:Fin 4) : Prop where
  nzI:x i≠0
  nzJ:x j≠0
  zero:∀ k,k≠i→k≠j→x k=0

theorem TwoSupport.symm {x:Fin 4→K} {i j:Fin 4} (h:TwoSupport x i j) : TwoSupport x j i :=
  ⟨h.nzJ,h.nzI,fun k hj hi=>h.zero k hi hj⟩

theorem centered_column_double [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (P:PlaneBasis (colSpace A B))
    {i j k l:Fin 4} (D:DoublePairs P i j k l) {g:J}
    (hg:Centered A B g i) : TwoSupport (fun p=>A p g) i j := by
  have hi:=(mul_ne_zero_iff.mp hg.1).1
  have hm:=col_mem A B (hg.active A B)
  have hj:A j g≠0:=fun hz=>hi (P.zero_on_same hm (P.same_symm.mp D.sameIJ) hz)
  obtain ⟨r,hr⟩:=centered_col_no_dense A B hMin hg
  have hall:=four_exhaust D.ij D.ik.symm D.jk.symm D.il.symm D.jl.symm D.kl
  have hk:A k g=0:=by
    rcases hall r with he|he|he|he
    · exact False.elim (hi (he ▸ hr))
    · exact False.elim (hj (he ▸ hr))
    · exact he ▸ hr
    · exact P.zero_on_same hm (P.same_symm.mp D.sameKL) (he ▸ hr)
  have hl:=P.zero_on_same hm D.sameKL hk
  refine ⟨hi,hj,fun p hp hq=>?_⟩
  rcases hall p with he|he|he|he
  · exact False.elim (hp he)
  · exact False.elim (hq he)
  · exact he.symm ▸ hk
  · exact he.symm ▸ hl

theorem DoublePairs.swapFirst {U:Submodule K (Vec (K:=K))} {P:PlaneBasis U}
    {i j k l:Fin 4} (D:DoublePairs P i j k l) : DoublePairs P j i k l :=
  ⟨D.ij.symm,D.jk,D.jl,D.ik,D.il,D.kl,P.same_symm.mp D.sameIJ,D.sameKL⟩
theorem DoublePairs.swapSecond {U:Submodule K (Vec (K:=K))} {P:PlaneBasis U}
    {i j k l:Fin 4} (D:DoublePairs P i j k l) : DoublePairs P i j l k :=
  ⟨D.ij,D.il,D.ik,D.jl,D.jk,D.kl.symm,D.sameIJ,P.same_symm.mp D.sameKL⟩
theorem DoublePairs.swapBlocks {U:Submodule K (Vec (K:=K))} {P:PlaneBasis U}
    {i j k l:Fin 4} (D:DoublePairs P i j k l) : DoublePairs P k l i j :=
  ⟨D.kl,D.ik.symm,D.jk.symm,D.il.symm,D.jl.symm,D.ij,D.sameKL,D.sameIJ⟩

theorem centered_row_zero_at_partner
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    {i j:Fin 4} (hij:i≠j) {g:J}
    (hg:Centered A B g i) (hA:TwoSupport (fun p=>A p g) i j) : B g j=0 := by
  by_contra hn
  exact hij.symm (hg.2 j (mul_ne_zero hA.nzJ hn))

/-- Both rows cannot occupy three nonzero coordinates crossing opposite
column blocks. Their actual independent pair has a full endpoint, but
then two disjoint reached coordinate pairs violate the dense-row star
constraint. -/
theorem no_double_dense_rows [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    (hTriple:AllActiveTripleZero A B)
    (hRankA:Module.finrank K (colSpace A B)=2)
    (hRankB:Module.finrank K (rowSpace A B)=2)
    {i j k l:Fin 4} (hij:i≠j) (hik:i≠k) (hil:i≠l)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g h:J} (hg:Centered A B g i) (hh:Centered A B h k)
    (gA:TwoSupport (fun p=>A p g) i j) (hA:TwoSupport (fun p=>A p h) k l)
    (gBk:B g k≠0) (gBl:B g l≠0) (hBi:B h i≠0) (hBj:B h j≠0) : False := by
  have gBj:=centered_row_zero_at_partner A B hij hg gA
  have hBl:=centered_row_zero_at_partner A B hkl hh hA
  have hgne:g≠h:=fun he=>hA.nzI (he ▸ gA.zero k hik.symm hjk.symm)
  have hIndA:¬∃ c:K,∀ p,A p h=c*A p g:=by
    rintro ⟨c,he⟩
    exact hA.nzI (by rw [he,gA.zero k hik.symm hjk.symm,mul_zero])
  have hIndB:¬∃ c:K,∀ p,B h p=c*B g p:=by
    rintro ⟨c,he⟩
    exact hBj (by rw [he,gBj,mul_zero])
  obtain ⟨E⟩:=pairEndpoint_of_viable hgne
    (independent_pair_viable_22 A B hMin hN1 hTriple hRankA hRankB (hg.active A B) (hh.active A B) hIndA hIndB)
  have hR1:(framePair A B g h).Reach j k:=by
    refine ⟨?_,Or.inr (Or.inr ?_)⟩
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
        gA.zero k hik.symm hjk.symm,hA.zero j hjk hjl,gBj,
        gA.nzJ,hA.nzI,gBk,hBj,mul_ne_zero_iff]
    · exact hh.1
  have hR2:(framePair A B g h).Reach i l:=by
    refine ⟨?_,Or.inl (Or.inl ?_)⟩
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
        gA.zero l hil.symm hjl.symm,hA.zero i hik hil,hBl,
        gA.nzI,hA.nzJ,gBl,hBi,mul_ne_zero_iff]
    · exact hg.1
  exact no_disjoint_reach_B A B hMin E hjk hij.symm hjl hik.symm hkl hil
    gBj gBk (mul_ne_zero_iff.mp hg.1).2 gBl
    (by exact hR1) (by exact hR2)

/-- If both rows are at most two-supported, adjacency to one of the
opposite coordinates must occur, because pure active rows are
impossible. -/
theorem row_two_choice [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B)
    {i j k l:Fin 4} (hij:i≠j) (hik:i≠k) (hil:i≠l)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g:J} (hg:Centered A B g i) (hA:TwoSupport (fun p=>A p g) i j)
    (hNotDense:¬(B g k≠0∧B g l≠0)) :
    TwoSupport (fun p=>B g p) i k∨TwoSupport (fun p=>B g p) i l := by
  have hi:=(mul_ne_zero_iff.mp hg.1).2
  have hj:=centered_row_zero_at_partner A B hij hg hA
  obtain ⟨p,hpi,hp⟩:=(minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hg.1).1 hi).2
  have hall:=four_exhaust hij hik.symm hjk.symm hil.symm hjl.symm hkl
  have aux (h0:B g k≠0) : TwoSupport (fun p=>B g p) i k := by
    have hl:B g l=0:=by_contra (fun hn=>hNotDense ⟨h0,hn⟩)
    refine ⟨hi,h0,fun p hpi hpk=>?_⟩
    rcases hall p with he|he|he|he
    · exact False.elim (hpi he)
    · exact he.symm ▸ hj
    · exact False.elim (hpk he)
    · exact he.symm ▸ hl
  have aux' (h0:B g l≠0) : TwoSupport (fun p=>B g p) i l := by
    have hk:B g k=0:=by_contra (fun hn=>hNotDense ⟨hn,h0⟩)
    refine ⟨hi,h0,fun p hpi hpl=>?_⟩
    rcases hall p with he|he|he|he
    · exact False.elim (hpi he)
    · exact he.symm ▸ hj
    · exact he.symm ▸ hk
    · exact False.elim (hpl he)
  rcases hall p with he|he|he|he
  · exact False.elim (hpi he)
  · exact False.elim (hp (he.symm ▸ hj))
  · exact Or.inl (aux (he ▸ hp))
  · exact Or.inr (aux' (he ▸ hp))

end
end SafeSerialFour.FinalRanks
