import SerialFour.CharThreeTracedMain
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.FinalRadical
import SerialFour.FinalPartnerCancel
import SerialFour.LowBBase
import SerialFour.DetFour

open Matrix
open scoped BigOperators
namespace SerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

def vc (t : K) : Fin 4→K := ![-1,-1,0,t-1]
def vc3 (t : K) : Fin 4→K := ![-t,-t,1-t,0]
def zc (t : K) : Fin 4→K := ![0,0,1,t]
def diffRow (i j : Fin 4) : Fin 4→K := fun k=>if k=i then 1 else if k=j then -1 else 0
def beta (B : Matrix J (Fin 4) K) (t : K) (d : J) : K :=
  -B d 0-B d 1+(t-1)*B d 3
def sumRow (B : Matrix J (Fin 4) K) (d : J) : K :=
  B d 0+B d 1+B d 2+B d 3

/-- Active donor at center i choosing the singleton 2. Both scalar
factors remain actual nonzero entries of the original matrices. -/
structure AtTwo (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (t : K) (g : J) (i : Fin 4) where
  c : K
  r : K
  cn : c≠0
  rn : r≠0
  ni : i≠2
  tne : t≠1
  col : ∀ k,A k g=c*vc t k
  row : ∀ k,B g k=r*diffRow i 2 k

theorem vc_ne {t : K} (ht : t≠1) {i : Fin 4} (hi : i≠2) : vc t i≠0 := by
  fin_cases i <;> simp_all [vc,sub_ne_zero]

namespace AtTwo
variable {t : K} {g : J} {i : Fin 4}
variable (E : AtTwo A B t g i)
include E

theorem center : Centered A B g i := by
  refine ⟨?_,?_⟩
  · rw [E.col,E.row]
    simp [diffRow,E.cn,E.rn,vc_ne E.tne E.ni]
  · intro k hk
    by_contra hn
    by_cases h2 : k=2
    · subst k
      exact hk (by simp [E.col,vc])
    · exact hk (by simp [E.row,diffRow,hn,h2])

theorem active : IsActive A B g :=
  ⟨i,(mul_ne_zero_iff.mp E.center.1).1,(mul_ne_zero_iff.mp E.center.1).2⟩

theorem trace : (B*A) g g=E.c*E.r*vc t i := by
  rw [centered_trace A B E.center,E.col,E.row]
  simp [diffRow]
  ring

theorem trace_ne : (B*A) g g≠0 := centered_trace_ne A B E.center

theorem gram_out (d : J) : (B*A) g d=E.r*(A i d-A 2 d) := by
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases i
  · simp [E.row,diffRow]
    ring
  · simp [E.row,diffRow]
    ring
  · exact False.elim (E.ni rfl)
  · simp [E.row,diffRow]
    ring

theorem gram_in (d : J) : (B*A) d g=E.c*beta B t d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,E.col,vc,beta]
  ring

theorem pair_formula {d : J} (hd : ¬IsActive A B d) :
    pairTerm (B*A) g d= -E.c*E.r*(A i d-A 2 d)*beta B t d := by
  simp [pairTerm,gram_trace_zero_of_inactive A B hd,E.gram_out,E.gram_in]
  ring

theorem pair_ne_iff {d : J} (hd : ¬IsActive A B d) :
    pairTerm (B*A) g d≠0 ↔ (A i d-A 2 d)≠0∧beta B t d≠0 := by
  rw [E.pair_formula hd]
  simp [E.cn,E.rn,mul_ne_zero_iff]

theorem partner_inactive (hM : MinimumFailure A B) {d : J}
    (hT : pairTerm (B*A) g d≠0) : ¬IsActive A B d :=
  fun hd=>hT (senior_pair_zero_of_noFlag A B hM.1 (minimum_noFlag A B hM) E.active hd)

/-- The row of this N1 has support exactly its center and target.
A mixed partner cannot have a nonzero column entry at the center:
the transposed senior support theorem would require a third row
entry of this N1. -/
theorem partner_col_center_zero (hM : MinimumFailure A B) {d : J}
    (hT : pairTerm (B*A) g d≠0) : A i d=0 := by
  by_contra hn
  obtain ⟨j,H⟩:=center_row_partner A B hM E.center.1 hT hn
  obtain ⟨r,s,hir,his,h2r,h2s,hrs⟩:=PairData.exists_complement_pair i 2 E.ni
  have hz : ∀ k,k≠i→k≠2→B g k=0 := by intro k hi h2; simp [E.row,diffRow,hi,h2]
  by_cases hrj : r=j
  · have hsj : s≠j := fun he=>hrs (hrj.trans he.symm)
    exact (H.gRest s (Ne.symm his) hsj).1 (hz s (Ne.symm his) (Ne.symm h2s))
  · exact (H.gRest r (Ne.symm hir) hrj).1 (hz r (Ne.symm hir) (Ne.symm h2r))

theorem partner_pure_if_row_center (hM : MinimumFailure A B) {d : J}
    (hT : pairTerm (B*A) g d≠0) (hb : B d i≠0) :
    CenterColumnPartner A B g d i 2 := by
  obtain ⟨j,H⟩:=center_column_partner A B hM E.center.1 hT hb
  have he : j=2 := by
    by_contra hn
    exact mul_ne_zero E.cn (vc_ne E.tne hn) ((E.col j).symm.trans H.gAj)
  exact he ▸ H

theorem exists_partner (hM : MinimumFailure A B) :
    ∃d,pairTerm (B*A) g d≠0 := by
  obtain ⟨d,_,hd⟩ := minimum_nonzero_trace_partner_charThree A B hM g E.trace_ne
  exact ⟨d,hd⟩

end AtTwo

/-- Extract the singleton-target representation from a normalized
plane at z=(0,0,1,t), using the actual row sum and support lemma. -/
theorem atTwo_of_column (P : NormalizedPlane A B) {t : K}
    (ht : t≠1) (hz : ∀k,P.z k=zc t k)
    {g : J}{i : Fin 4} (H : Centered A B g i) (hi : i≠2)
    {c : K} (hc : c≠0) (ha : ∀k,A k g=c*(P.z k-P.z 2)) :
    Nonempty (AtTwo A B t g i) := by
  let r:=B g i
  have hr : r≠0 := (mul_ne_zero_iff.mp H.1).2
  have col (k : Fin 4) : A k g=c*vc t k := by
    rw [ha,hz,hz]
    fin_cases k <;> simp [zc,vc]
  have row0 (k : Fin 4) (hki : k≠i) (hk2 : k≠2) : B g k=0 := by
    apply P.row_support A B H hc ha k hki
    rw [hz,hz]
    fin_cases k <;> simp_all [zc]
  have hsum := P.row_sum g (H.active A B)
  have h2 : B g 2= -r := by
    rw [Fin.sum_univ_four] at hsum
    fin_cases i
    · have h1:=row0 1 (by decide) (by decide)
      have h3:=row0 3 (by decide) (by decide)
      simp [h1,h3] at hsum
      change B g 2= -B g 0
      linear_combination hsum
    · have h0:=row0 0 (by decide) (by decide)
      have h3:=row0 3 (by decide) (by decide)
      simp [h0,h3] at hsum
      change B g 2= -B g 1
      linear_combination hsum
    · exact False.elim (hi rfl)
    · have h0:=row0 0 (by decide) (by decide)
      have h1:=row0 1 (by decide) (by decide)
      simp [h0,h1] at hsum
      change B g 2= -B g 3
      linear_combination hsum
  exact ⟨⟨c,r,hc,hr,hi,ht,col,fun k=>by
    by_cases hki:k=i
    · subst k; simp [diffRow,r]
    · by_cases hk2:k=2
      · subst k; simpa [diffRow,hki] using h2
      · simp [diffRow,hki,hk2,row0 k hki hk2]⟩⟩

/-- Necessary exact support for a mixed partner of the common-target
donor at i, with the second chosen donor centered at j. -/
structure MixedShape (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (d : J) (i j : Fin 4) : Prop where
  Ai : A i d=0
  A2 : A 2 d≠0
  B2 : B d 2=0
  B3 : B d 3≠0
  either : (∀k,k≠2→A k d=0)∨
    (A j d=A 2 d ∧ A 3 d=0 ∧ B d i=0 ∧ B d j=0)

theorem partner_shape (hM : MinimumFailure A B) {t : K} {g h d : J} {i j : Fin 4}
    (E : AtTwo A B t g i) (E' : AtTwo A B t h j)
    (hij : i≠j) (hi3 : i≠3) (hj3 : j≠3)
    (hT : pairTerm (B*A) g d≠0) : MixedShape A B d i j := by
  have hn:=E.partner_inactive hM hT
  have hin:=E.partner_col_center_zero hM hT
  obtain ⟨hx,hbeta⟩:=(E.pair_ne_iff hn).mp hT
  have ha2 : A 2 d≠0 := by simpa [hin] using hx
  have hb2 : B d 2=0 := (mul_eq_zero.mp (no_active_prod A B hn 2)).resolve_left ha2
  by_cases hbi : B d i=0
  · have hbj : B d j=0 := by
      by_contra hb
      have haj : A j d=0 := (mul_eq_zero.mp (no_active_prod A B hn j)).resolve_right hb
      have hT' : pairTerm (B*A) h d≠0 :=
        (E'.pair_ne_iff hn).mpr ⟨by simpa [haj] using ha2,hbeta⟩
      have H:=E'.partner_pure_if_row_center hM hT' hb
      exact H.dRest i E.ni hbi
    have hb3 : B d 3≠0 := by
      obtain ⟨k,hk⟩:=(minimum_bilateral A B hM).2 d
      have hall:=four_exhaust hij (Ne.symm E.ni) (Ne.symm E'.ni) (Ne.symm hi3) (Ne.symm hj3) (by decide : (2:Fin 4)≠3)
      rcases hall k with h|h|h|h
      · exact False.elim (hk (h ▸ hbi))
      · exact False.elim (hk (h ▸ hbj))
      · exact False.elim (hk (h ▸ hb2))
      · exact h ▸ hk
    have ha3 : A 3 d=0 := (mul_eq_zero.mp (no_active_prod A B hn 3)).resolve_right hb3
    refine ⟨hin,ha2,hb2,hb3,?_⟩
    by_cases haj : A j d=0
    · left
      intro k hk
      have hall:=four_exhaust hij (Ne.symm E.ni) (Ne.symm E'.ni) (Ne.symm hi3) (Ne.symm hj3) (by decide : (2:Fin 4)≠3)
      rcases hall k with h|h|h|h
      · exact h ▸ hin
      · exact h ▸ haj
      · exact False.elim (hk h)
      · exact h ▸ ha3
    · right
      have hT0 : pairTerm (B*A) h d=0 := by
        by_contra ht
        exact haj (E'.partner_col_center_zero hM ht)
      have he : A j d-A 2 d=0 := by
        by_contra hz
        exact ((E'.pair_ne_iff hn).mpr ⟨hz,hbeta⟩) hT0
      exact ⟨sub_eq_zero.mp he,ha3,hbi,hbj⟩
  · have H:=E.partner_pure_if_row_center hM hT hbi
    exact ⟨hin,ha2,hb2,H.dRest 3 (by decide),Or.inl H.dPure⟩

end
end SerialFour.FinalRanks.DoubleSame

#print axioms SerialFour.FinalRanks.DoubleSame.AtTwo.partner_col_center_zero
#print axioms SerialFour.FinalRanks.DoubleSame.partner_shape
