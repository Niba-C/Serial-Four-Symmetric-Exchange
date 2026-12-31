import SafeSerialFour.SafeCharFour
import SafeSerialFour.SplitMix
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

/-- An off-center coefficient toward the opposite double-class coordinate is impossible. -/
theorem no_mirror_mix (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {n : J} (M : Mix P s r l k b a n) : B n r=0 := by
  by_contra hNr
  obtain ⟨d,hUnequal⟩ := S.exists_unequal G hMin
  obtain ⟨hBk,hSum,hIn⟩ := S.mirror.mix_cut H hMin hTriple M hNr hUnequal.symm
  have hPairSum : B d r+B d s+B d l=0 := by
    rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBk,add_zero] at hSum
    exact hSum
  have hNoBoth : B d r=0∨B d s=0 := by
    by_contra hh
    push_neg at hh
    have hAr := (mul_eq_zero.mp (no_active_prod A B hIn r)).resolve_right hh.1
    have hAs := (mul_eq_zero.mp (no_active_prod A B hIn s)).resolve_right hh.2
    exact hUnequal (hAr.trans hAs.symm)
  have hSome : B d r≠0∨B d s≠0 := by
    by_contra hh
    push_neg at hh
    have hBl : B d l=0 := by rw [hh.1,hh.2,zero_add,zero_add] at hPairSum; exact hPairSum
    obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).2 d
    rcases four_exhaust S.hrs S.hrk.symm S.hsk.symm S.hrl.symm S.hsl.symm S.hkl i with he|he|he|he
    · exact hi (he.symm ▸ hh.1)
    · exact hi (he.symm ▸ hh.2)
    · exact hi (he.symm ▸ hBk)
    · exact hi (he.symm ▸ hBl)
  rcases hNoBoth with hBr|hBs
  · have hBs := hSome.resolve_left (not_not_intro hBr)
    have hBl : B d l= -B d s := by linear_combination hPairSum-hBr
    have hAs := (mul_eq_zero.mp (no_active_prod A B hIn s)).resolve_right hBs
    have hAl := (mul_eq_zero.mp (no_active_prod A B hIn l)).resolve_right (by rw [hBl]; exact neg_ne_zero.mpr hBs)
    have hAr : A r d≠0 := by rwa [hAs] at hUnequal
    have heG : (B*A) d g≠0 := by
      rw [G.cross_col S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl d,hBr,hBl,zero_add]
      have he : -a*B d s+(b-a)*(-B d s)= -b*B d s := by ring
      rw [he]
      exact mul_ne_zero G.scale_ne (mul_ne_zero (neg_ne_zero.mpr S.bn) hBs)
    have hGe := inactive_sumzero_cross_zero hMin hIn hSum (G.factor_active S.an) hAr heG
    rw [G.cross_row S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl] at hGe
    have hAk : A k d=A r d := (sub_eq_zero.mp ((mul_eq_zero.mp hGe).resolve_left G.Br)).symm
    have hNd : (B*A) n d≠0 := by
      rw [Matrix.mul_apply,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,M.Bl,hAs,hAl]
      simp only [mul_zero,zero_mul,add_zero]
      exact mul_ne_zero hNr hAr
    have hdN : (B*A) d n≠0 := by
      rw [Matrix.mul_apply,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBr,M.Ar,hBk,M.Ak,M.As]
      simp only [zero_mul,mul_zero,zero_add]
      exact mul_ne_zero (by rw [hBl]; exact neg_ne_zero.mpr hBs) (mul_ne_zero S.bn M.scale_ne)
    have hT : pairTerm (B*A) n d≠0 := by simp [pairTerm,gram_trace_zero_of_inactive A B hIn,hNd,hdN]
    have hAct : A l n*B n l≠0 := by rw [M.Ak]; exact mul_ne_zero (mul_ne_zero S.bn M.scale_ne) M.Bk
    obtain ⟨j,C⟩ := center_column_partner A B hMin hAct hT (by rw [hBl]; exact neg_ne_zero.mpr hBs)
    by_cases hj : r=j
    · exact hAr (hAk ▸ C.dPure k (fun he=>S.hrk (hj.trans he.symm)))
    · exact hAr (C.dPure r hj)
  · have hBr := hSome.resolve_right (not_not_intro hBs)
    have hBl : B d l= -B d r := by linear_combination hPairSum-hBs
    have hAr := (mul_eq_zero.mp (no_active_prod A B hIn r)).resolve_right hBr
    have hAs : A s d≠0 := by rw [hAr] at hUnequal; exact Ne.symm hUnequal
    have heH : (B*A) d h≠0 := by
      rw [H.cross_col S.hrs.symm S.hsl S.hsk S.hrl S.hrk S.hkl.symm d,hBk,hBs,zero_add,mul_zero,add_zero]
      exact mul_ne_zero H.scale_ne (mul_ne_zero (neg_ne_zero.mpr S.bn) hBr)
    have hHe := inactive_sumzero_cross_zero hMin hIn hSum (H.factor_active S.bn) hAs heH
    have hAl := (mul_eq_zero.mp (no_active_prod A B hIn l)).resolve_right (by rw [hBl]; exact neg_ne_zero.mpr hBr)
    rw [H.cross_row S.hrs.symm S.hsl S.hsk S.hrl S.hrk S.hkl.symm,hAl,sub_zero] at hHe
    exact mul_ne_zero H.Br hAs hHe

end SplitFrame
end
end SafeSerialFour.FinalRanks
#print axioms SafeSerialFour.FinalRanks.SplitFrame.no_mirror_mix
