import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoublePlaneGeometry

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

/-- The four actual centered donors of the grid. No rescaling of the
underlying field entries is required for the serial construction. -/
structure DoubleGrid (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K) where
  i:Fin 4
  j:Fin 4
  k:Fin 4
  l:Fin 4
  ij:i≠j
  ik:i≠k
  il:i≠l
  jk:j≠k
  jl:j≠l
  kl:k≠l
  g:J
  h:J
  p:J
  q:J
  gi:Centered A B g i
  hj:Centered A B h j
  pk:Centered A B p k
  ql:Centered A B q l
  gA:TwoSupport (fun r=>A r g) i j
  hA:TwoSupport (fun r=>A r h) j i
  pA:TwoSupport (fun r=>A r p) k l
  qA:TwoSupport (fun r=>A r q) l k
  gB:TwoSupport (fun r=>B g r) i k
  hB:TwoSupport (fun r=>B h r) j l
  pB:TwoSupport (fun r=>B p r) k i
  qB:TwoSupport (fun r=>B q r) l j

theorem opposite_rows_same_target_impossible
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hRank:Module.finrank K (rowSpace A B)=2)
    {i j k l:Fin 4} (hij:i≠j) (hik:i≠k) (hil:i≠l)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g h q:J} (hg:Centered A B g i) (hh:Centered A B h j) (hq:Centered A B q l)
    (gB:TwoSupport (fun r=>B g r) i k) (hB:TwoSupport (fun r=>B h r) j k) : False := by
  have gBj:=gB.zero j hij.symm hjk
  have hBi:=hB.zero i hij hik
  have hm:B g i*B h j-B g j*B h i≠0:=by
    rw [gBj,hBi,zero_mul,sub_zero]
    exact mul_ne_zero gB.nzI hB.nzI
  obtain ⟨a,b,he⟩:=rank_two_vec_span (rowSpace A B) hRank (row_mem A B (hg.active A B))
    (row_mem A B (hh.active A B)) i j hm _ (row_mem A B (hq.active A B))
  exact (mul_ne_zero_iff.mp hq.1).2 (by rw [he,gB.zero l hil.symm hkl.symm,hB.zero l hjl.symm hkl.symm];simp)

theorem grid_complete_rows [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hRank:Module.finrank K (rowSpace A B)=2)
    {i j k l:Fin 4} (hij:i≠j) (hik:i≠k) (hil:i≠l)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g h p q:J} (hg:Centered A B g i) (hh:Centered A B h j)
    (hp:Centered A B p k) (hq:Centered A B q l)
    (gA:TwoSupport (fun r=>A r g) i j) (hA:TwoSupport (fun r=>A r h) j i)
    (pA:TwoSupport (fun r=>A r p) k l) (qA:TwoSupport (fun r=>A r q) l k)
    (gB:TwoSupport (fun r=>B g r) i k) (hB:TwoSupport (fun r=>B h r) j l) :
    Nonempty (DoubleGrid A B) := by
  have gBj:=gB.zero j hij.symm hjk
  have hBi:=hB.zero i hij hil
  have gBl:=gB.zero l hil.symm hkl.symm
  have hBk:=hB.zero k hjk.symm hkl
  have hm:B g i*B h j-B g j*B h i≠0:=by
    rw [gBj,hBi,zero_mul,sub_zero]
    exact mul_ne_zero gB.nzI hB.nzI
  have hspan:=rank_two_vec_span (rowSpace A B) hRank (row_mem A B (hg.active A B))
    (row_mem A B (hh.active A B)) i j hm
  obtain ⟨a,b,hp'⟩:=hspan _ (row_mem A B (hp.active A B))
  obtain ⟨c,d,hq'⟩:=hspan _ (row_mem A B (hq.active A B))
  have ha:a≠0:=fun he=>(mul_ne_zero_iff.mp hp.1).2 (by rw [hp',he,hBk];simp)
  have hd:d≠0:=fun he=>(mul_ne_zero_iff.mp hq.1).2 (by rw [hq',he,gBl];simp)
  have hbp:B p l=0:=centered_row_zero_at_partner A B hkl hp pA
  have hbq:B q k=0:=centered_row_zero_at_partner A B hkl.symm hq qA
  have hb:b=0:= (mul_eq_zero.mp (show b*B h l=0 from by simpa [hp',gBl] using hbp)).resolve_right hB.nzJ
  have hc:c=0:= (mul_eq_zero.mp (show c*B g k=0 from by simpa [hq',hBk] using hbq)).resolve_right gB.nzJ
  have pB:TwoSupport (fun r=>B p r) k i:=by
    refine ⟨(mul_ne_zero_iff.mp hp.1).2,?_,fun r hr hs=>?_⟩
    · rw [hp',hb];simp [ha,gB.nzI]
    · rw [hp',hb,gB.zero r hs hr];simp
  have qB:TwoSupport (fun r=>B q r) l j:=by
    refine ⟨(mul_ne_zero_iff.mp hq.1).2,?_,fun r hr hs=>?_⟩
    · rw [hq',hc];simp [hd,hB.nzI]
    · rw [hq',hc,hB.zero r hs hr];simp
  exact ⟨⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,g,h,p,q,hg,hh,hp,hq,gA,hA,pA,qA,gB,hB,pB,qB⟩⟩

/-- A block with two at-most-two-supported centered rows gives the grid,
since those rows must choose different opposite targets. -/
theorem grid_of_good_block [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hRank:Module.finrank K (rowSpace A B)=2)
    {i j k l:Fin 4} (hij:i≠j) (hik:i≠k) (hil:i≠l)
    (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g h p q:J} (hg:Centered A B g i) (hh:Centered A B h j)
    (hp:Centered A B p k) (hq:Centered A B q l)
    (gA:TwoSupport (fun r=>A r g) i j) (hA:TwoSupport (fun r=>A r h) j i)
    (pA:TwoSupport (fun r=>A r p) k l) (qA:TwoSupport (fun r=>A r q) l k)
    (hgGood:¬(B g k≠0∧B g l≠0)) (hhGood:¬(B h k≠0∧B h l≠0)) :
    Nonempty (DoubleGrid A B) := by
  have hgB:=row_two_choice A B hMin hij hik hil hjk hjl hkl hg gA hgGood
  have hhB:=row_two_choice A B hMin hij.symm hjk hjl hik hil hkl hh hA hhGood
  rcases hgB with gB|gB <;> rcases hhB with hB|hB
  · exact False.elim (opposite_rows_same_target_impossible A B hRank hij hik hil hjk hjl hkl hg hh hq gB hB)
  · exact grid_complete_rows A B hMin hRank hij hik hil hjk hjl hkl hg hh hp hq gA hA pA qA gB hB
  · exact grid_complete_rows A B hMin hRank hij hil hik hjl hjk hkl.symm hg hh hq hp gA hA qA pA gB hB
  · exact False.elim (opposite_rows_same_target_impossible A B hRank hij hil hik hjl hjk hkl.symm hg hh hp gB hB)

/-- A double-double active column has an actual grid whenever both
active factor ranks are two. -/
theorem double_grid_exists [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    (hTriple:AllActiveTripleZero A B)
    (hRankA:Module.finrank K (colSpace A B)=2)
    (hRankB:Module.finrank K (rowSpace A B)=2)
    (P:PlaneBasis (colSpace A B)) {i j k l:Fin 4} (D:DoublePairs P i j k l) :
    Nonempty (DoubleGrid A B) := by
  obtain ⟨g,hg⟩:=centered_exists A B hMin.1 hN1 i
  obtain ⟨h,hh⟩:=centered_exists A B hMin.1 hN1 j
  obtain ⟨p,hp⟩:=centered_exists A B hMin.1 hN1 k
  obtain ⟨q,hq⟩:=centered_exists A B hMin.1 hN1 l
  have gA:=centered_column_double A B hMin P D hg
  have hA:=centered_column_double A B hMin P D.swapFirst hh
  have pA:=centered_column_double A B hMin P D.swapBlocks hp
  have qA:=centered_column_double A B hMin P D.swapBlocks.swapFirst hq
  have goodP (g':J) (hg':Centered A B g' i) (ga:TwoSupport (fun r=>A r g') i j)
      (gb:B g' k≠0∧B g' l≠0) :
      ¬(B p i≠0∧B p j≠0)∧¬(B q i≠0∧B q j≠0) := by
    constructor
    · intro hb
      exact no_double_dense_rows A B hMin hN1 hTriple hRankA hRankB D.ij D.ik D.il D.jk D.jl D.kl
        hg' hp ga pA gb.1 gb.2 hb.1 hb.2
    · intro hb
      exact no_double_dense_rows A B hMin hN1 hTriple hRankA hRankB D.ij D.il D.ik D.jl D.jk D.kl.symm
        hg' hq ga qA gb.2 gb.1 hb.1 hb.2
  by_cases hgN:B g k≠0∧B g l≠0
  · obtain ⟨hpN,hqN⟩:=goodP g hg gA hgN
    exact grid_of_good_block A B hMin hRankB D.kl D.ik.symm D.jk.symm D.il.symm D.jl.symm D.ij
      hp hq hg hh pA qA gA hA hpN hqN
  by_cases hhN:B h k≠0∧B h l≠0
  · have hpN:¬(B p i≠0∧B p j≠0):=by
      intro hb
      exact no_double_dense_rows A B hMin hN1 hTriple hRankA hRankB D.ij.symm D.jk D.jl D.ik D.il D.kl
        hh hp hA pA hhN.1 hhN.2 hb.2 hb.1
    have hqN:¬(B q i≠0∧B q j≠0):=by
      intro hb
      exact no_double_dense_rows A B hMin hN1 hTriple hRankA hRankB D.ij.symm D.jl D.jk D.il D.ik D.kl.symm
        hh hq hA qA hhN.2 hhN.1 hb.2 hb.1
    exact grid_of_good_block A B hMin hRankB D.kl D.ik.symm D.jk.symm D.il.symm D.jl.symm D.ij
      hp hq hg hh pA qA gA hA hpN hqN
  exact grid_of_good_block A B hMin hRankB D.ij D.ik D.il D.jk D.jl D.kl
    hg hh hp hq gA hA pA qA hgN hhN

end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.double_grid_exists
