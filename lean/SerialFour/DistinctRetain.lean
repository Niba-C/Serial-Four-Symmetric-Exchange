import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.OrderedLocal

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure DistinctRetainShape (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (r s k l : Fin 4) (g h d : J) : Prop where
  Agr : A r g≠0
  Ags : A s g≠0
  Agk : A k g≠0
  Ahr : A r h≠0
  Ahs : A s h≠0
  Ahk : A k h=0
  Bgr : B g r≠0
  Bgs : B g s=0
  Bgk : B g k=0
  Bhr : B h r=0
  Bhs : B h s≠0
  Bhk : B h k=0
  Bgl : B g l≠0
  Bhl : B h l≠0
  Adr : A r d=0
  Ads : A s d≠0
  Adk : A k d=0
  Adl : A l d≠0
  Bdr : B d r=0
  Bds : B d s=0
  Bdk : B d k≠0
  Bdl : B d l≠0
  proportional : A r g*A s h=A r h*A s g

/-- A paired reach condition in actual ordered triple notation. -/
theorem ordered_minor_product_zero {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {r s k : Fin 4} {g h d : J}
    (hNo : NoLocalReach (A.submatrix ![r,s,k] ![g,h,d]) (B.submatrix ![g,h,d] ![r,s,k]))
    (i j a b : Fin 3)
    (ha : A ((![r,s,k] : Fin 3→Fin 4) i) ((![g,h,d] : Fin 3→J) a)*
          B ((![g,h,d] : Fin 3→J) a) ((![r,s,k] : Fin 3→Fin 4) i)≠0) :
    (A (![r,s,k] i) (![g,h,d] a)*A (![r,s,k] j) (![g,h,d] b)-
      A (![r,s,k] i) (![g,h,d] b)*A (![r,s,k] j) (![g,h,d] a))*
    (B (![g,h,d] a) (![r,s,k] i)*B (![g,h,d] b) (![r,s,k] j)-
      B (![g,h,d] a) (![r,s,k] j)*B (![g,h,d] b) (![r,s,k] i))=0 :=
  noLocal_product hNo (i:=i) (j:=j) (g:=a) (h:=b) (Or.inl ha)

theorem distinct_retain_shape_fixed [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {g h d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h d) (hFull : PairedFull A B g h d q)
    (hg : A r g*B g r≠0) (hh : A s h*B h s≠0) (hd : A l d*B d l≠0)
    (hgo : A s g*B g s=0) (hho : A r h*B h r=0)
    (hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0)
    (hProp : A r g*A s h=A r h*A s g) :
    DistinctRetainShape A B r s k l g h d∨DistinctRetainShape A B s r k l h g d := by
  obtain ⟨Agr,Bgr⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨Ahs,Bhs⟩ := mul_ne_zero_iff.mp hh
  obtain ⟨Adl,Bdl⟩ := mul_ne_zero_iff.mp hd
  have hMul : A r h*A s g≠0 := by rw [←hProp]; exact mul_ne_zero Agr Ahs
  obtain ⟨Ahr,Ags⟩ := mul_ne_zero_iff.mp hMul
  have Bgs := (mul_eq_zero.mp hgo).resolve_left Ags
  have Bhr := (mul_eq_zero.mp hho).resolve_left Ahr
  let X := A.submatrix (![r,s,k] : Fin 3→Fin 4) (![g,h,d] : Fin 3→J)
  let Y := B.submatrix (![g,h,d] : Fin 3→J) (![r,s,k] : Fin 3→Fin 4)
  have hNo : NoLocalReach X Y := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  have hA_rk : A r g*A k h-A r h*A k g≠0 := by
    intro hz
    have he := det_minorA3 X 0 1 2 0 1 2
    have hX : (X.submatrix ![0,1,2] ![0,1,2]).det=X.det := by
      have hId : (![0,1,2] : Fin 3→Fin 3)=id := by funext i; fin_cases i <;> rfl
      rw [hId,Matrix.submatrix_id_id]
    rw [hX] at he
    change (A r g*A s h-A r h*A s g)*_ - _*(A r g*A k h-A r h*A k g)=A r g*X.det at he
    rw [hProp,sub_self,hz,zero_mul,mul_zero,sub_self] at he
    exact mul_ne_zero Agr hTriple.1 he.symm
  have hA_sk : A s g*A k h-A s h*A k g≠0 := by
    intro hz
    have he : A s g*(A r g*A k h-A r h*A k g)=0 := by
      linear_combination A r g*hz+A k g*hProp
    exact mul_ne_zero Ags hA_rk he
  have hBrk : B g r*B h k-B g k*B h r=0 :=
    (mul_eq_zero.mp (ordered_minor_product_zero hNo 0 2 0 1 hg)).resolve_left hA_rk
  have hBsk : B h s*B g k-B h k*B g s=0 := by
    have he : (A s h*A k g-A s g*A k h)*(B h s*B g k-B h k*B g s)=0 :=
      ordered_minor_product_zero hNo 1 2 1 0 hh
    exact (mul_eq_zero.mp he).resolve_left (by simpa [neg_sub] using neg_ne_zero.mpr hA_sk)
  have Bhk : B h k=0 := by
    rw [Bhr,mul_zero,sub_zero] at hBrk
    exact (mul_eq_zero.mp hBrk).resolve_left Bgr
  have Bgk : B g k=0 := by
    rw [Bgs,mul_zero,sub_zero] at hBsk
    exact (mul_eq_zero.mp hBsk).resolve_left Bhs
  have Bdk : B d k≠0 := by
    intro hz
    apply hTriple.2
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply,Bgk,Bhk,hz]
  have Adk := (mul_eq_zero.mp hdo.2.2).resolve_right Bdk
  have Bgl : B g l≠0 := by
    obtain ⟨_,⟨i,hir,hi⟩⟩ := minimum_no_pure_active A B hMin Agr Bgr
    have hall := four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i
    rcases hall with he|he|he|he
    · exact False.elim (hir he)
    · exact False.elim (hi (he.symm ▸ Bgs))
    · exact False.elim (hi (he.symm ▸ Bgk))
    · exact he ▸ hi
  have Bhl : B h l≠0 := by
    obtain ⟨_,⟨i,his,hi⟩⟩ := minimum_no_pure_active A B hMin Ahs Bhs
    have hall := four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i
    rcases hall with he|he|he|he
    · exact False.elim (hi (he.symm ▸ Bhr))
    · exact False.elim (his he)
    · exact False.elim (hi (he.symm ▸ Bhk))
    · exact he ▸ hi
  have hAdrg : A r d*A k g=0 := by
    have he : (A r g*A k d-A r d*A k g)*(B g r*B d k-B g k*B d r)=0 :=
      ordered_minor_product_zero hNo 0 2 0 2 hg
    rw [Adk,Bgk,mul_zero,zero_sub,zero_mul,sub_zero] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mul_ne_zero Bgr Bdk))
  have hAdsh : A s d*A k h=0 := by
    have he : (A s h*A k d-A s d*A k h)*(B h s*B d k-B h k*B d s)=0 :=
      ordered_minor_product_zero hNo 1 2 1 2 hh
    rw [Adk,Bhk,mul_zero,zero_sub,zero_mul,sub_zero] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mul_ne_zero Bhs Bdk))
  by_cases Agk : A k g=0
  · have Ahk : A k h≠0 := by
      intro hz
      exact hA_rk (by rw [Agk,hz,mul_zero,mul_zero,sub_zero])
    have Ads := (mul_eq_zero.mp hAdsh).resolve_right Ahk
    have Adr : A r d≠0 := by
      intro hz; apply hTriple.1; rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply,hz,Ads,Adk]
    have Bdr := (mul_eq_zero.mp hdo.1).resolve_left Adr
    have Bds : B d s=0 := by
      have he : (A r g*A s d-A r d*A s g)*(B g r*B d s-B g s*B d r)=0 :=
        ordered_minor_product_zero hNo 0 1 0 2 hg
      rw [Ads,Bgs,mul_zero,zero_sub,zero_mul,sub_zero] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero Adr Ags)))).resolve_left Bgr
    exact Or.inr ⟨Ahs,Ahr,Ahk,Ags,Agr,Agk,Bhs,Bhr,Bhk,Bgs,Bgr,Bgk,Bhl,Bgl,
      Ads,Adr,Adk,Adl,Bds,Bdr,Bdk,Bdl,by linear_combination hProp⟩
  · have Adr := (mul_eq_zero.mp hAdrg).resolve_right Agk
    have Ads : A s d≠0 := by
      intro hz; apply hTriple.1; rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply,Adr,hz,Adk]
    have Ahk := (mul_eq_zero.mp hAdsh).resolve_left Ads
    have Bds := (mul_eq_zero.mp hdo.2.1).resolve_left Ads
    have Bdr : B d r=0 := by
      have he : (A s h*A r d-A s d*A r h)*(B h s*B d r-B h r*B d s)=0 :=
        ordered_minor_product_zero hNo 1 0 1 2 hh
      rw [Adr,Bhr,mul_zero,zero_sub,zero_mul,sub_zero] at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero Ads Ahr)))).resolve_left Bhs
    exact Or.inl ⟨Agr,Ags,Agk,Ahr,Ahs,Ahk,Bgr,Bgs,Bgk,Bhr,Bhs,Bhk,Bgl,Bhl,
      Adr,Ads,Adk,Adl,Bdr,Bds,Bdk,Bdl,hProp⟩

end
end SerialFour

#print axioms SerialFour.distinct_retain_shape_fixed
