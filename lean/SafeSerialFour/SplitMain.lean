import SafeSerialFour.SafeCharFour
import SafeSerialFour.SplitNoMix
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

omit H in theorem row_of_center_r (hNo : ∀d,Centered A B d r→¬∃c:K,c≠0∧∀i,A i d=c*(P.z i-P.z l))
    {d : J} (hd : Centered A B d r) :
    ∃x:K,∀i,B d i=x*B g i := by
  obtain ⟨i,j,c,hi,hij,hc,he⟩ := P.column_shape d (hd.active A B)
  have hir : i=r := hd.2 _ hi.1
  subst i
  have hj : j=k := by
    rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl j with hh|hh|hh|hh
    · exact False.elim (hij (congrArg P.z hh).symm)
    · exact False.elim (hij (by rw [hh,S.zr,S.zs]))
    · exact hh
    · exact False.elim (hNo d hd ⟨c,hc,fun i=>by rw [he,hh]⟩)
  obtain ⟨D⟩ := S.splitArc hd ⟨c,hc,fun i=>by rw [he,hj]⟩
  refine ⟨B d r/B g r,fun i=>?_⟩
  rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with hh|hh|hh|hh
  · rw [hh,div_mul_cancel₀ _ G.Br]
  · rw [hh,D.Bs,G.Bs,mul_zero]
  · rw [hh,D.Bk,G.Bk,mul_neg,div_mul_cancel₀ _ G.Br]
  · rw [hh,D.Bl,G.Bl,mul_zero]

theorem row_of_center_k (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {d : J} (hd : Centered A B d k) : ∃x:K,∀i,B d i=x*B g i := by
  obtain ⟨D⟩ := S.singleton_mix_shape G H hMin hTriple hd
  have hz : B d s=0 := S.mirror.no_mirror_mix H G hMin hTriple D
  have hk : B d k= -B d r := by linear_combination D.Bsum-hz
  refine ⟨B d r/B g r,fun i=>?_⟩
  rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with hh|hh|hh|hh
  · rw [hh,div_mul_cancel₀ _ G.Br]
  · rw [hh,hz,G.Bs,mul_zero]
  · rw [hh,hk,G.Bk,mul_neg,div_mul_cancel₀ _ G.Br]
  · rw [hh,D.Bl,G.Bl,mul_zero]

theorem rank_impossible (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    (hNo0 : ∀d,Centered A B d r→¬∃c:K,c≠0∧∀i,A i d=c*(P.z i-P.z l))
    (hNo1 : ∀d,Centered A B d s→¬∃c:K,c≠0∧∀i,A i d=c*(P.z i-P.z k)) : False := by
  have hAll (d : J) (hd : IsActive A B d) :
      (∃x:K,∀i,B d i=x*B g i)∨(∃x:K,∀i,B d i=x*B h i) := by
    obtain ⟨i,hi⟩ := P.n1 d hd
    rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with hh|hh|hh|hh
    · exact Or.inl (S.row_of_center_r G hNo0 (hh ▸ hi))
    · exact Or.inr (S.mirror.row_of_center_r H hNo1 (hh ▸ hi))
    · exact Or.inl (S.row_of_center_k G H hMin hTriple (hh ▸ hi))
    · exact Or.inr (S.mirror.row_of_center_k H G hMin hTriple (hh ▸ hi))
  have hLe : rowSpace A B≤pairPlane (fun i=>B g i) (fun i=>B h i) := by
    unfold rowSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    have hd : IsActive A B d.val := (mem_activeSet A B d.val).mp d.property
    change (fun i=>B d.val i)∈pairPlane (fun i=>B g i) (fun i=>B h i)
    apply (pairPlane_mem_iff _ _ _).mpr
    rcases hAll d.val hd with ⟨x,hx⟩|⟨y,hy⟩
    · exact ⟨x,0,fun i=>by simp [hx i]⟩
    · exact ⟨0,y,fun i=>by simp [hy i]⟩
  have hrank := Submodule.finrank_mono hLe
  rw [P.rankB,pairPlane_finrank _ _ (fun he=>G.Br (congrFun he r)) (S.independent G H).2] at hrank
  omega

end SplitFrame

theorem NormalizedPlane.no_split_target (P : NormalizedPlane A B)
    (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    (t : K) (ht : t≠0) (ht1 : t≠1)
    (hz0 : P.z 0=0) (hz1 : P.z 1=0) (hz2 : P.z 2=1) (hz3 : P.z 3=t)
    {g h : J} (hg : Centered A B g 0) (hh : Centered A B h 1)
    (hAg : ∃c:K,c≠0∧∀i,A i g=c*(P.z i-P.z 2))
    (hAh : ∃c:K,c≠0∧∀i,A i h=c*(P.z i-P.z 3))
    (hNoSame0 : ∀d,Centered A B d 0→¬∃c:K,c≠0∧∀i,A i d=c*(P.z i-P.z 3))
    (hNoSame1 : ∀d,Centered A B d 1→¬∃c:K,c≠0∧∀i,A i d=c*(P.z i-P.z 2)) : False := by
  let S : SplitFrame P 0 1 2 3 1 t :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,hz0,hz1,hz2,hz3,one_ne_zero,ht,ht1.symm⟩
  obtain ⟨G⟩ := S.splitArc hg hAg
  obtain ⟨H⟩ := S.mirror.splitArc hh hAh
  exact S.rank_impossible G H hMin hTriple hNoSame0 hNoSame1

end
end SafeSerialFour.FinalRanks
#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.no_split_target
