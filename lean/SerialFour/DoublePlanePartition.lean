import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.FinalZeroGeometry
import SerialFour.LowBFinish

open Matrix
open scoped BigOperators
namespace SerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

/-- A plane with two disjoint double coordinate classes. -/
structure DoublePairs {U:Submodule K (Vec (K:=K))} (P:PlaneBasis U) (i j k l:Fin 4) : Prop where
  ij:i≠j
  ik:i≠k
  il:i≠l
  jk:j≠k
  jl:j≠l
  kl:k≠l
  sameIJ:P.Same i j
  sameKL:P.Same k l

def HasDoublePairs {U:Submodule K (Vec (K:=K))} (P:PlaneBasis U) : Prop :=
  ∃ i j k l,DoublePairs P i j k l

/-- The only facts needed for the finite coordinate-partition reduction.
Each actual center has nonzero coordinates on both vectors, zero
somewhere in each, and no other active coordinate. -/
def PlaneCover (U V:Submodule K (Vec (K:=K))) : Prop :=
  ∀ i:Fin 4,∃ x∈U,∃ y∈V,x i≠0∧y i≠0∧(∃ j,x j=0)∧(∃ j,y j=0)∧
    ∀ j,j≠i → x j=0∨y j=0

theorem planeCover_swap {U V:Submodule K (Vec (K:=K))} (h:PlaneCover U V) :
    PlaneCover V U := by
  intro i
  obtain ⟨x,hx,y,hy,hxi,hyi,hxz,hyz,hall⟩:=h i
  exact ⟨y,hy,x,hx,hyi,hxi,hyz,hxz,fun j hj=>(hall j hj).symm⟩

/-- If the first plane has a double, either its complement is a double
or the second plane has two disjoint doubles. This is an elementary
support argument, not a classification of enumerated field values. -/
private theorem exists_third4 : ∀ i j : Fin 4, i≠j → ∃ k : Fin 4, i≠k ∧ j≠k := by decide

theorem double_from_first {U V:Submodule K (Vec (K:=K))}
    (P:PlaneBasis U) (Q:PlaneBasis V) (h:PlaneCover U V)
    {i j:Fin 4} (hij:i≠j) (hsame:P.Same i j) :
    HasDoublePairs P∨HasDoublePairs Q := by
  obtain ⟨k,hik,hjk⟩:=exists_third4 i j hij
  obtain ⟨l,hil,hjl,hkl⟩:=PairData.exists_fourth i j k hij hik hjk
  by_cases hklSame:P.Same k l
  · exact Or.inl ⟨i,j,k,l,⟨hij,hik,hil,hjk,hjl,hkl,hsame,hklSame⟩⟩
  obtain ⟨x,hx,y,hy,hxi,hyi,hxz,hyz,hCover⟩:=h i
  obtain ⟨x',hx',y',hy',hxj,hyj,hxz',hyz',hCover'⟩:=h j
  have hxNZ:x≠0:=fun e=>hxi (congrFun e i)
  have hx'NZ:x'≠0:=fun e=>hxj (congrFun e j)
  have hyNZ:y≠0:=fun e=>hyi (congrFun e i)
  have hy'NZ:y'≠0:=fun e=>hyj (congrFun e j)
  have hxj':x j≠0:=fun e=>hxi (P.zero_on_same hx (P.same_symm.mp hsame) e)
  have hxi':x' i≠0:=fun e=>hxj (P.zero_on_same hx' hsame e)
  have hyj':y j=0:=(hCover j hij.symm).resolve_left hxj'
  have hyi':y' i=0:=(hCover' i hij).resolve_left hxi'
  have hc : (y k=0 ∧ Q.Same j k)∨(y l=0∧Q.Same j l) := by
    by_cases hk:x k=0
    · have hn:x l≠0:=fun he=>hklSame ((P.zero_same_iff hx hxNZ hk).mp he)
      have hz: y l=0:=(hCover l hil.symm).resolve_left hn
      exact Or.inr ⟨hz,(Q.zero_same_iff hy hyNZ hyj').mp hz⟩
    · have hz:y k=0:=(hCover k hik.symm).resolve_left hk
      exact Or.inl ⟨hz,(Q.zero_same_iff hy hyNZ hyj').mp hz⟩
  have hc' : (y' k=0 ∧ Q.Same i k)∨(y' l=0∧Q.Same i l) := by
    by_cases hk:x' k=0
    · have hn:x' l≠0:=fun he=>hklSame ((P.zero_same_iff hx' hx'NZ hk).mp he)
      have hz:y' l=0:=(hCover' l hjl.symm).resolve_left hn
      exact Or.inr ⟨hz,(Q.zero_same_iff hy' hy'NZ hyi').mp hz⟩
    · have hz:y' k=0:=(hCover' k hjk.symm).resolve_left hk
      exact Or.inl ⟨hz,(Q.zero_same_iff hy' hy'NZ hyi').mp hz⟩
  right
  rcases hc with ⟨hyk,hjk'⟩|⟨hyl,hjl'⟩ <;> rcases hc' with ⟨hy'k,hik'⟩|⟨hy'l,hil'⟩
  · exact False.elim (hyi (Q.zero_on_same hy (Q.same_symm.mp hik') hyk))
  · exact ⟨i,l,j,k,⟨hil,hij,hik,hjl.symm,hkl.symm,hjk,hil',hjk'⟩⟩
  · exact ⟨i,k,j,l,⟨hik,hij,hil,hjk.symm,hkl,hjl,hik',hjl'⟩⟩
  · exact False.elim (hyi (Q.zero_on_same hy (Q.same_symm.mp hil') hyl))

theorem either_double_planes {U V:Submodule K (Vec (K:=K))}
    (P:PlaneBasis U) (Q:PlaneBasis V) (h:PlaneCover U V) :
    HasDoublePairs P∨HasDoublePairs Q := by
  by_cases hDouble:∃ i j:Fin 4,i≠j∧P.Same i j
  · obtain ⟨i,j,hij,hs⟩:=hDouble
    exact double_from_first P Q h hij hs
  · push_neg at hDouble
    obtain ⟨x,hx,y,hy,hx0,hy0,⟨r,hr⟩,_,hCover⟩:=h 0
    have hr0:r≠0:=fun he=>hx0 (he ▸ hr)
    obtain ⟨s,hs0,hsr⟩:=exists_third4 0 r hr0.symm
    obtain ⟨k,hk0,hkr,hks⟩:=PairData.exists_fourth (0:Fin 4) r s hr0.symm hs0 hsr
    have hxNZ:x≠0:=fun e=>hx0 (congrFun e 0)
    have hyNZ:y≠0:=fun e=>hy0 (congrFun e 0)
    have hs:x s≠0:=fun hz=>hDouble r s hsr ((P.zero_same_iff hx hxNZ hr).mp hz)
    have hk:x k≠0:=fun hz=>hDouble r k hkr ((P.zero_same_iff hx hxNZ hr).mp hz)
    have hys:y s=0:=(hCover s hs0.symm).resolve_left hs
    have hyk:y k=0:=(hCover k hk0.symm).resolve_left hk
    rcases double_from_first Q P (planeCover_swap h) hks ((Q.zero_same_iff hy hyNZ hys).mp hyk) with H|H
    · exact Or.inr H
    · exact Or.inl H

/-- Actual minimum N1 frame provides the abstract centered plane cover. -/
theorem actual_planeCover [CharP K 3] (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B) :
    PlaneCover (colSpace A B) (rowSpace A B) := by
  intro i
  obtain ⟨d,hd⟩:=centered_exists A B hMin.1 hN1 i
  have hAct:=hd.active A B
  have ⟨hA,hB⟩:=mul_ne_zero_iff.mp hd.1
  obtain ⟨hAz,hBz⟩:=minimum_nonzero_trace_no_dense A B hMin d (centered_trace_ne A B hd)
  exact ⟨fun i=>A i d,col_mem A B hAct,fun i=>B d i,row_mem A B hAct,
    hA,hB,hAz,hBz,fun j hj=>mul_eq_zero.mp (by by_contra hn; exact hj (hd.2 j hn))⟩

end
end SerialFour.FinalRanks

#print axioms SerialFour.FinalRanks.either_double_planes
