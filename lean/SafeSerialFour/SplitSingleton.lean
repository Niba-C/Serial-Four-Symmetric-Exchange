import SafeSerialFour.SafeCharFour
import SafeSerialFour.SplitCut
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
namespace SplitFrame
variable {P : NormalizedPlane A B} {r s k l : Fin 4} {a b : K}
variable (S : SplitFrame P r s k l a b)
include S
variable {g h : J} (G : SplitArc A B r s k l a b g) (H : SplitArc A B s r l k b a h)
include G H

theorem no_single_to_single (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {n : J} (hn : Centered A B n k)
    (hAn : ∃ c : K,c≠0∧∀i,A i n=c*(P.z i-P.z l)) : False := by
  obtain ⟨c,hc,he⟩ := hAn
  have hrn : A r n= -b*c := by rw [he,S.zr,S.zl]; ring
  have hsn : A s n= -b*c := by rw [he,S.zs,S.zl]; ring
  have hkn : A k n=(a-b)*c := by rw [he,S.zk,S.zl]; ring
  have hln : A l n=0 := by rw [he,sub_self,mul_zero]
  have hAr : A r n≠0 := by rw [hrn]; exact mul_ne_zero (neg_ne_zero.mpr S.bn) hc
  have hAs : A s n≠0 := by rw [hsn]; exact mul_ne_zero (neg_ne_zero.mpr S.bn) hc
  have hAk : A k n≠0 := by rw [hkn]; exact mul_ne_zero (sub_ne_zero.mpr S.ab) hc
  have hBr : B n r=0 := by
    by_contra h
    exact S.hrk (hn.2 r (mul_ne_zero hAr h))
  have hBs : B n s=0 := by
    by_contra h
    exact S.hsk (hn.2 s (mul_ne_zero hAs h))
  have hBk : B n k≠0 := (mul_ne_zero_iff.mp hn.1).2
  have hBl : B n l= -B n k := by
    have hSum := P.row_sum n (hn.active A B)
    rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBr,hBs,zero_add,zero_add] at hSum
    linear_combination hSum
  have hGAr : A r g≠0 := by rw [G.Ar]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne
  have hGAs : A s g≠0 := by rw [G.As]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne
  have hGAl : A l g≠0 := by rw [G.Al]; exact mul_ne_zero (sub_ne_zero.mpr S.ab.symm) G.scale_ne
  have hGBk : B g k≠0 := by rw [G.Bk]; exact neg_ne_zero.mpr G.Br
  have hNBl : B n l≠0 := by rw [hBl]; exact neg_ne_zero.mpr hBk
  have hIndA : ¬∃x:K,∀i,A i n=x*A i g := by
    rintro ⟨x,hx⟩
    exact hAk (by rw [hx k,G.Ak,mul_zero])
  have hIndB : ¬∃x:K,∀i,B n i=x*B g i := by
    rintro ⟨x,hx⟩
    exact hNBl (by rw [hx l,G.Bl,mul_zero])
  have hAbsent : ¬PairViable A B g n := by
    intro hv
    have hne : g≠n := by
      intro hh; exact hAk (hh ▸ G.Ak)
    obtain ⟨E⟩ := pairEndpoint_of_viable hne hv
    have hk : (framePair A B g n).Reach r k := by
      refine ⟨?_,Or.inl (Or.inl (G.factor_active S.an))⟩
      change (A r g*A k n-A r n*A k g)*(B g r*B n k-B g k*B n r)≠0
      rw [G.Ak,hBr,mul_zero,mul_zero,sub_zero,sub_zero]
      exact mul_ne_zero (mul_ne_zero hGAr hAk) (mul_ne_zero G.Br hBk)
    have hl : (framePair A B g n).Reach r l := by
      refine ⟨?_,Or.inl (Or.inl (G.factor_active S.an))⟩
      change (A r g*A l n-A r n*A l g)*(B g r*B n l-B g l*B n r)≠0
      rw [hln,G.Bl,mul_zero,zero_sub,zero_mul,sub_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hAr hGAl)) (mul_ne_zero G.Br hNBl)
    have hkl : (framePair A B g n).Reach k l := by
      refine ⟨?_,Or.inl (Or.inr hn.1)⟩
      change (A k g*A l n-A k n*A l g)*(B g k*B n l-B g l*B n k)≠0
      rw [G.Ak,G.Bl,zero_mul,zero_sub,zero_mul,sub_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hAk hGAl)) (mul_ne_zero hGBk hNBl)
    exact no_triangle_reach_A E (minimum_noFlag A B hMin) S.hrk S.hrl S.hrs S.hkl
      S.hsk.symm S.hsl.symm hk hl hkl hGAs
  let phi : Fin 4→K := fun i=>if i=r then a-b else if i=s then 0 else if i=k then b else -a
  have pr : phi r=a-b := by simp [phi]
  have ps : phi s=0 := by simp [phi,S.hrs.symm]
  have pk : phi k=b := by simp [phi,S.hrk.symm,S.hsk.symm]
  have pl : phi l= -a := by simp [phi,S.hrl.symm,S.hsl.symm,S.hkl.symm]
  have hpne : phi≠0 := fun hh=>S.bn (pk.symm.trans (congrFun hh k))
  have hpMem : phi∈pairPlane (fun i=>B g i) (fun i=>B n i) := by
    apply (pairPlane_mem_iff _ _ _).mpr
    refine ⟨(a-b)/B g r,a/B n k,fun i=>?_⟩
    rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with hi|hi|hi|hi
    · rw [hi,pr,hBr,mul_zero,add_zero,div_mul_cancel₀ _ G.Br]
    · rw [hi,ps,G.Bs,hBs,mul_zero,mul_zero,add_zero]
    · rw [hi,pk,G.Bk,div_mul_cancel₀ _ hBk]; field_simp [G.Br] <;> ring
    · rw [hi,pl,G.Bl,hBl,mul_zero,zero_add]; field_simp [hBk] <;> ring
  have hpSum : ∑i,phi i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,pr,ps,pk,pl]; ring
  have hpZ : ∑i,phi i*P.z i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,pr,ps,pk,pl,S.zr,S.zs,S.zk,S.zl]; ring
  obtain ⟨d,D⟩ := S.mirror.exists_left_atom H G hMin hTriple
  have hdval : evalRow A.transpose d phi≠0 := by
    rw [evalRow,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl]
    simp only [Matrix.transpose_apply,D.Ar,D.As,D.Ak,pr,ps,pk,pl,zero_mul,zero_add,add_zero]
    exact mul_ne_zero D.Al S.bn
  obtain ⟨hW,_,_⟩ := P.lowB hMin hTriple (G.active S.an) (hn.active A B)
    hIndA hIndB hAbsent phi hpne hpMem hpSum hpZ d hdval
  obtain ⟨x,y,hxy⟩ := (pairPlane_mem_iff _ _ _).mp hW
  exact D.Br (by rw [hxy s,G.Bs,hBs,mul_zero,mul_zero,add_zero])

theorem singleton_mix_shape (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {n : J} (hn : Centered A B n k) : Nonempty (Mix P r s k l a b n) := by
  obtain ⟨i,j,c,hi,hij,hc,he⟩ := P.column_shape n (hn.active A B)
  have hik : i=k := hn.2 _ hi.1
  subst i
  rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl j with hj|hj|hj|hj
  · apply S.mix_of_double hn
    exact ⟨c,hc,fun i=>by rw [he,hj,S.zr,sub_zero]⟩
  · apply S.mix_of_double hn
    exact ⟨c,hc,fun i=>by rw [he,hj,S.zs,sub_zero]⟩
  · exact False.elim (hij (congrArg P.z hj).symm)
  · exact False.elim (S.no_single_to_single G H hMin hTriple hn ⟨c,hc,fun i=>by rw [he,hj]⟩)
end SplitFrame
end
end SafeSerialFour.FinalRanks
#print axioms SafeSerialFour.FinalRanks.SplitFrame.singleton_mix_shape
