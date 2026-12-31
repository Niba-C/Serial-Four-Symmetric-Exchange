import SafeSerialFour.SafeCharFour
import SafeSerialFour.SplitSingleton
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
variable {g : J} (G : SplitArc A B r s k l a b g)
include G

theorem mix_cut (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {n : J} (M : Mix P r s k l a b n) (hNs : B n s≠0)
    {d : J} (hUnequal : A r d≠A s d) :
    B d l=0∧(∑i,B d i)=0∧¬IsActive A B d := by
  have hNa : A k n*B n k≠0 := by rw [M.Ak]; exact mul_ne_zero (mul_ne_zero S.an M.scale_ne) M.Bk
  have hGAr : A r g≠0 := by rw [G.Ar]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne
  have hGAs : A s g≠0 := by rw [G.As]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne
  have hGAl : A l g≠0 := by rw [G.Al]; exact mul_ne_zero (sub_ne_zero.mpr S.ab.symm) G.scale_ne
  have hNak : A k n≠0 := (mul_ne_zero_iff.mp hNa).1
  have hIndA : ¬∃x:K,∀i,A i n=x*A i g := by
    rintro ⟨x,hx⟩
    exact hNak (by rw [hx k,G.Ak,mul_zero])
  have hIndB : ¬∃x:K,∀i,B n i=x*B g i := by
    rintro ⟨x,hx⟩
    exact hNs (by rw [hx s,G.Bs,mul_zero])
  have hAbsent : ¬PairViable A B g n := by
    intro hv
    have hne : g≠n := by intro hh; exact hNak (hh ▸ G.Ak)
    obtain ⟨E⟩ := pairEndpoint_of_viable hne hv
    have hk : (framePair A B g n).Reach r k := by
      refine ⟨?_,Or.inr (Or.inr hNa)⟩
      change (A r g*A k n-A r n*A k g)*(B g r*B n k-B g k*B n r)≠0
      rw [G.Ak,G.Bk,mul_zero,sub_zero]
      have he : B g r*B n k-(-B g r)*B n r= -(B g r*B n s) := by linear_combination B g r*M.Bsum
      rw [he]
      exact mul_ne_zero (mul_ne_zero hGAr hNak) (neg_ne_zero.mpr (mul_ne_zero G.Br hNs))
    have hs : (framePair A B g n).Reach s k := by
      refine ⟨?_,Or.inr (Or.inr hNa)⟩
      change (A s g*A k n-A s n*A k g)*(B g s*B n k-B g k*B n s)≠0
      rw [G.Ak,G.Bs,G.Bk,mul_zero,sub_zero,zero_mul,zero_sub]
      exact mul_ne_zero (mul_ne_zero hGAs hNak) (neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr G.Br) hNs))
    exact Source33.no_star_of_missing A B E (minimum_noFlag A B hMin) S.hrk.symm S.hsk.symm S.hkl
      S.hrs S.hrl S.hsl (Or.inl ⟨G.Ak,hGAl⟩) (PairData.reach_symm.mp hk) (PairData.reach_symm.mp hs)
  let phi : Fin 4→K := fun i=>if i=r then 1 else if i=s then -1 else 0
  have pr : phi r=1 := by simp [phi]
  have ps : phi s= -1 := by simp [phi,S.hrs.symm]
  have pk : phi k=0 := by simp [phi,S.hrk.symm,S.hsk.symm]
  have pl : phi l=0 := by simp [phi,S.hrl.symm,S.hsl.symm]
  have hpne : phi≠0 := fun hh=>one_ne_zero (pr.symm.trans (congrFun hh r))
  have hpMem : phi∈pairPlane (fun i=>B g i) (fun i=>B n i) := by
    apply (pairPlane_mem_iff _ _ _).mpr
    let y : K := -1/B n s
    let x : K := (1-y*B n r)/B g r
    have hxr : x*B g r=1-y*B n r := by dsimp [x]; exact div_mul_cancel₀ _ G.Br
    have hys : y*B n s= -1 := by dsimp [y]; exact div_mul_cancel₀ _ hNs
    refine ⟨x,y,fun i=>?_⟩
    rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with hi|hi|hi|hi
    · rw [hi,pr,hxr]; ring
    · rw [hi,ps,G.Bs,mul_zero,zero_add,hys]
    · rw [hi,pk,G.Bk]
      linear_combination hxr+hys-y*M.Bsum
    · rw [hi,pl,G.Bl,M.Bl,mul_zero,mul_zero,add_zero]
  have hpSum : ∑i,phi i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,pr,ps,pk,pl]; ring
  have hpZ : ∑i,phi i*P.z i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,pr,ps,pk,pl,S.zr,S.zs,S.zk,S.zl]; ring
  have hdval : evalRow A.transpose d phi≠0 := by
    rw [evalRow,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl]
    simp only [Matrix.transpose_apply,pr,ps,pk,pl,mul_one,mul_neg,neg_add_eq_sub,mul_zero,add_zero]
    simpa [sub_eq_add_neg] using (sub_ne_zero.mpr hUnequal)
  obtain ⟨hW,hIn,_⟩ := P.lowB hMin hTriple (G.active S.an)
    (⟨k,hNak,M.Bk⟩ : IsActive A B n) hIndA hIndB hAbsent phi hpne hpMem hpSum hpZ d hdval
  obtain ⟨x,y,hxy⟩ := (pairPlane_mem_iff _ _ _).mp hW
  refine ⟨by rw [hxy l,G.Bl,M.Bl,mul_zero,mul_zero,add_zero],?_,hIn⟩
  rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hxy r,hxy s,hxy k,hxy l,G.Bs,G.Bk,G.Bl,M.Bl]
  linear_combination y*M.Bsum

theorem exists_unequal (hMin : MinimumFailure A B) : ∃d,A r d≠A s d := by
  by_contra h
  push_neg at h
  have h1 := congrFun (congrFun hMin.1 r) r
  have h2 := congrFun (congrFun hMin.1 s) r
  change (∑ d,A r d*B d r)=(1:Matrix (Fin 4) (Fin 4) K) r r at h1
  change (∑ d,A s d*B d r)=(1:Matrix (Fin 4) (Fin 4) K) s r at h2
  simp only [Matrix.one_apply_eq] at h1
  rw [Matrix.one_apply_ne S.hrs.symm] at h2
  simp only [h] at h1
  exact one_ne_zero (h1.symm.trans h2)

end SplitFrame
end
end SafeSerialFour.FinalRanks
#print axioms SafeSerialFour.FinalRanks.SplitFrame.mix_cut
