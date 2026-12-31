import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2MissingO

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

structure AxisK (_H : DenseO2At A B g r s k l δ) (d : J) : Prop where
  Ar : A r d=A k d
  As : A s d=0
  Ak : A k d≠0
  Al : A l d=0
  Br : B d r= -B d k
  Bs : B d s=0
  Bk : B d k≠0
  Bl : B d l=0

theorem axis_of_fixed [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {h : J} (hr : A r h=A k h) (hs : A s h=0) (hk : A k h≠0) (hl : A l h=0)
    (hBk : B h k≠0) (hBl : B h l=0) (hSum : B h r+B h s+B h k=0) :
    H.AxisK h := by
  have ht := H.activeK_noN_fixed hMin C hr hs hk hl hBk hBl hSum
  have he : A k h*(B h r+B h k)=0 := by
    rw [Matrix.mul_apply,H.sum,hr,hs,hl] at ht
    linear_combination ht
  have hBr : B h r= -B h k := by
    have hh := (mul_eq_zero.mp he).resolve_left hk
    linear_combination hh
  have hBs : B h s=0 := by linear_combination hSum-hBr
  exact ⟨hr,hs,hk,hl,hBr,hBs,hBk,hBl⟩

theorem activeK_axis [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {d : J} (hd : A k d*B d k≠0) : H.AxisK d∨H.swapRS.AxisK d := by
  obtain ⟨hAk,hBk⟩ := mul_ne_zero_iff.mp hd
  have hL := H.activeK_left hMin C hd
  obtain ⟨hBl,hSum,hEq,hZ⟩ := H.left_missingK hMin C hL hBk
  rcases hEq with he|he <;> rcases hZ with hz|hz
  · exact False.elim (hAk (he.2.trans hz.1))
  · exact Or.inl (H.axis_of_fixed hMin C he.2.symm hz.1 hAk (he.1.trans hz.1) hBk hBl hSum)
  · exact Or.inr (H.swapRS.axis_of_fixed hMin (H.both_swapRS C)
      he.2.symm hz.1 hAk (he.1.trans hz.1) hBk hBl (by simpa [add_comm (B d s) (B d r)] using hSum))
  · exact False.elim (hAk (he.2.trans hz.1))

theorem axis_trace_zero {d : J} (D : H.AxisK d) : (B*A) d d=0 := by
  rw [Matrix.mul_apply,H.sum,D.Ar,D.As,D.Al,D.Br]
  ring

theorem axis_pair_condition [SafeCharFour K] (hMin : MinimumFailure A B)
    {d : J} (D : H.AxisK d) (e : J) :
    (A k e-A r e)*(B e r+B e k)=0 := by
  have hT := minimum_zero_trace_active_all_pair_zero A B hMin d (H.axis_trace_zero D)
    ⟨k,mul_ne_zero D.Ak D.Bk⟩ e
  have hde : (B*A) d e=B d k*(A k e-A r e) := by
    rw [Matrix.mul_apply,H.sum,D.Br,D.Bs,D.Bl]; ring
  have hed : (B*A) e d=A k d*(B e r+B e k) := by
    rw [Matrix.mul_apply,H.sum,D.Ar,D.As,D.Al]; ring
  unfold pairTerm at hT
  rw [H.axis_trace_zero D,zero_mul,zero_sub,neg_eq_zero,hde,hed] at hT
  by_contra hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  exact mul_ne_zero (mul_ne_zero D.Bk ha) (mul_ne_zero D.Ak hb) hT

theorem axes_same_center_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    {d e : J} (D : H.AxisK d) (E : H.swapKL.AxisK e) : False := by
  have h := H.axis_pair_condition hMin D e
  have hr : A r e≠0 := by rw [E.Ar]; exact E.Ak
  have hb : B e r≠0 := by rw [E.Br]; exact neg_ne_zero.mpr E.Bk
  rw [E.Al,E.Bl,zero_sub,add_zero] at h
  exact mul_ne_zero (neg_ne_zero.mpr hr) hb h

/-- Once one k-axis orientation is chosen, every l-active donor has
the opposite active-row center. -/
theorem opposite_axis [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {d e : J} (D : H.AxisK d) (he : A l e*B e l≠0) : H.swapRS.swapKL.AxisK e := by
  rcases H.swapKL.activeK_axis hMin (H.both_swapKL C) he with E|E
  · exact False.elim (H.axes_same_center_impossible hMin D E)
  · exact E

theorem axisK_unique_orientation [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {q d : J} (Q : H.swapRS.swapKL.AxisK q) (hd : A k d*B d k≠0) : H.AxisK d := by
  rcases H.activeK_axis hMin C hd with D|D
  · exact D
  · exact False.elim (H.swapRS.axes_same_center_impossible hMin D Q)

theorem inactive_diff_zero {d : J}
    (hIn : ∀ i,A i d*B d i=0)
    (hK : (A k d-A r d)*(B d r+B d k)=0)
    (hL : (A l d-A s d)*(B d s+B d l)=0) :
    (A r d-A k d)*B d r=0∧(A s d-A l d)*B d s=0 := by
  constructor
  · by_contra hn
    obtain ⟨hd,hb⟩ := mul_ne_zero_iff.mp hn
    have har := (mul_eq_zero.mp (hIn r)).resolve_right hb
    have hak : A k d≠0 := by intro hz; exact hd (by rw [har,hz,sub_self])
    have hbk := (mul_eq_zero.mp (hIn k)).resolve_left hak
    rw [har,hbk,sub_zero,add_zero] at hK
    exact mul_ne_zero hak hb hK
  · by_contra hn
    obtain ⟨hd,hb⟩ := mul_ne_zero_iff.mp hn
    have has := (mul_eq_zero.mp (hIn s)).resolve_right hb
    have hal : A l d≠0 := by intro hz; exact hd (by rw [has,hz,sub_self])
    have hbl := (mul_eq_zero.mp (hIn l)).resolve_left hal
    rw [has,hbl,sub_zero,add_zero] at hL
    exact mul_ne_zero hal hb hL

/-- Every trace-zero donor contributes zero to the two selected
row-difference coordinates. This includes inactive donors and all O types,
without choosing or combining proportional atoms. -/
theorem zero_trace_diff_zero [SafeCharFour K] (hMin : MinimumFailure A B) (C : H.BothCycles)
    {p q d : J} (P : H.AxisK p) (Q : H.swapRS.swapKL.AxisK q)
    (ht : (B*A) d d=0) :
    (A r d-A k d)*B d r=0∧(A s d-A l d)*B d s=0 := by
  have hK := H.axis_pair_condition hMin P d
  have hL := H.swapRS.swapKL.axis_pair_condition hMin Q d
  by_cases hdk : A k d*B d k=0
  · by_cases hdl : A l d*B d l=0
    · by_cases hIn : ∀ i,A i d*B d i=0
      · exact H.inactive_diff_zero hIn hK hL
      · push_neg at hIn
        obtain ⟨i,hi⟩ := hIn
        obtain ⟨j,j',hjj',hj,hj',_⟩ := minimum_O_two_active A B hMin d ht ⟨i,hi⟩
        have hS : A r d*B d r≠0∧A s d*B d s≠0 := by
          have hjS : j=r∨j=s := by
            rcases H.coincident_or_distinct j with he|he|he|he
            · exact Or.inl he
            · exact Or.inr he
            · exact False.elim (hj (he.symm ▸ hdk))
            · exact False.elim (hj (he.symm ▸ hdl))
          have hjS' : j'=r∨j'=s := by
            rcases H.coincident_or_distinct j' with he|he|he|he
            · exact Or.inl he
            · exact Or.inr he
            · exact False.elim (hj' (he.symm ▸ hdk))
            · exact False.elim (hj' (he.symm ▸ hdl))
          rcases hjS with h|h <;> rcases hjS' with he|he
          · exact False.elim (hjj' (h.trans he.symm))
          · exact ⟨h ▸ hj,he ▸ hj'⟩
          · exact ⟨he ▸ hj',h ▸ hj⟩
          · exact False.elim (hjj' (h.trans he.symm))
        have hL' : ¬H.Left d := by
          intro hLeft
          by_cases hBk : B d k=0
          · by_cases hBl : B d l=0
            · have hsum := H.left_sum_row_zero hMin hLeft
              rw [hBk,hBl,add_zero,add_zero] at hsum
              have he : (B*A) d d=B d r*(A r d-A s d) := by
                rw [Matrix.mul_apply,H.sum,hBk,hBl]
                linear_combination A s d*hsum
              rw [he] at ht
              exact mul_ne_zero (mul_ne_zero_iff.mp hS.1).2 (sub_ne_zero.mpr hLeft) ht
            · obtain ⟨_,_,_,ho⟩ := H.left_missingL hMin C hLeft hBl
              rcases ho with ho|ho
              · exact hS.1 (by rw [ho.1,zero_mul])
              · exact hS.2 (by rw [ho.1,zero_mul])
          · obtain ⟨_,_,_,ho⟩ := H.left_missingK hMin C hLeft hBk
            rcases ho with ho|ho
            · exact hS.1 (by rw [ho.1,zero_mul])
            · exact hS.2 (by rw [ho.1,zero_mul])
        have hR : ¬H.Right d := fun hR=>hS.1 (H.right_inactive hMin C hR r)
        have hAr : A r d=A s d := not_not.mp hL'
        have hEqK : A k d=A r d := by
          by_contra hn
          have hk := H.neutral_missingK hMin C hL' hR
          rw [←hAr] at hk
          have hBk := (mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr hn)
          rw [hBk,add_zero] at hK
          exact mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero_iff.mp hS.1).2 hK
        have hEqL : A l d=A s d := by
          by_contra hn
          have hBl := (mul_eq_zero.mp (H.neutral_missingL hMin C hL' hR)).resolve_left (sub_ne_zero.mpr hn)
          rw [hBl,add_zero] at hL
          exact mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero_iff.mp hS.2).2 hL
        simp [hEqK,hEqL]
    · have D := H.opposite_axis hMin C P hdl
      simp [D.As,D.Ar,D.Al]
  · have D := H.axisK_unique_orientation hMin C Q hdk
    simp [D.Ar,D.As,D.Al]

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2At.activeK_axis
#print axioms SafeSerialFour.DenseO2At.zero_trace_diff_zero
