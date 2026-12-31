import SerialFour.CharThreeResidualCore

open Matrix
open scoped BigOperators Matrix

namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def ax (A : Matrix (Fin 3) J K) (g : J) (j : Fin 2) : K :=
  A j.succ g / A 0 g

def bx (B : Matrix J (Fin 3) K) (g : J) (j : Fin 2) : K :=
  B g j.succ / B g 0

def ActiveZero (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (g : J) : Prop :=
  A 0 g ≠ 0 ∧ B g 0 ≠ 0

/-- Only failure of a serial triple STARTING at row zero is needed in
the normalized trace-free identity frame. -/
structure ZeroStart (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) : Prop where
  identity : A*B=1
  trace : ∀ d, donorTrace A B d = 0
  pair : ∀ g, ActiveZero A B g → ∃ h l, Compatible2 (pivotA A 0 g) (pivotB B 0 g) h l
  noSerial : ∀ g, ActiveZero A B g → ¬ Serial2 (pivotA A 0 g) (pivotB B 0 g)

private theorem succAbove_zero_eq (j : Fin 2) : (0 : Fin 3).succAbove j = j.succ := by
  fin_cases j <;> rfl

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

theorem pivotA_entry (g e : J) (j : Fin 2) :
    pivotA A 0 g j e = A j.succ e - ax A g j * A 0 e := by fin_cases j <;> rfl

theorem pivotB_entry (g e : J) (j : Fin 2) :
    pivotB B 0 g e j = B e j.succ - B e 0 * bx B g j := by fin_cases j <;> rfl

theorem ax_mul {g : J} (hg : ActiveZero A B g) (j : Fin 2) :
    ax A g j * A 0 g = A j.succ g := by
  unfold ax
  field_simp [hg.1]

theorem bx_mul {g : J} (hg : ActiveZero A B g) (j : Fin 2) :
    bx B g j * B g 0 = B g j.succ := by
  unfold bx
  field_simp [hg.2]

theorem norm_trace {g : J} (hg : ActiveZero A B g) :
    ax A g 0*bx B g 0 + ax A g 1*bx B g 1 = -1 := by
  have hh := H.trace g
  rw [donorTrace,Fin.sum_univ_three] at hh
  change A 1 g / A 0 g * (B g 1 / B g 0) +
    A 2 g / A 0 g * (B g 2 / B g 0) = -1
  field_simp [hg.1,hg.2]
  <;> linear_combination hh

theorem comp {g : J} (hg : ActiveZero A B g) :
    (ax A g 0*bx B g 0 = -1 ∧ ax A g 1*bx B g 1 = 0) ∨
    (ax A g 0*bx B g 0 = 0 ∧ ax A g 1*bx B g 1 = -1) := by
  have ht := H.norm_trace hg
  have hz := residual_zero_diag (H.noSerial g hg) (H.pair g hg)
  simp only [pivot_product_apply A B H.identity,ite_true] at hz
  rcases hz with hz|hz
  · change 1 + ax A g 0 * bx B g 0 = 0 at hz
    left
    exact ⟨by linear_combination hz,by linear_combination ht-hz⟩
  · change 1 + ax A g 1 * bx B g 1 = 0 at hz
    right
    exact ⟨by linear_combination ht-hz,by linear_combination hz⟩

theorem comp_other {g : J} (hg : ActiveZero A B g) {i j : Fin 2} (hij : i ≠ j)
    (hi : ax A g i * bx B g i = -1) : ax A g j * bx B g j = 0 := by
  have ht := H.norm_trace hg
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change ax A g 0 * bx B g 0 = -1 at hi
    change ax A g 1 * bx B g 1 = 0
    linear_combination ht-hi
  · change ax A g 1 * bx B g 1 = -1 at hi
    change ax A g 0 * bx B g 0 = 0
    linear_combination ht-hi
  · exact False.elim (hij rfl)

theorem comp_inactive {g : J} (hg : ActiveZero A B g) {i : Fin 2}
    (hi : ax A g i * bx B g i = -1) (e : J) :
    (A i.succ e - ax A g i * A 0 e)*(B e i.succ - B e 0 * bx B g i)=0 := by
  let j : Fin 2 := if i=0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hj := H.comp_other hg hij hi
  have hd : (pivotA A 0 g * pivotB B 0 g) j j ≠ 0 := by
    rw [pivot_product_apply A B H.identity,if_pos rfl]
    rw [succAbove_zero_eq]
    change 1 + ax A g j * bx B g j ≠ 0
    simp [hj]
  simpa only [H.pivotA_entry,H.pivotB_entry] using
    residual_inactive_at_comp (H.noSerial g hg) (H.pair g hg) hij hd e

theorem pure_or_zero_col {g e : J} (hg : ActiveZero A B g)
    (h0 : A (1:Fin 3) e - ax A g 0 * A 0 e ≠ 0)
    (h1 : A (2:Fin 3) e - ax A g 1 * A 0 e ≠ 0) :
    ∀ j : Fin 2, B e j.succ - B e 0 * bx B g j = 0 := by
  intro j
  by_contra hj
  have ha0 : pivotA A 0 g 0 e ≠ 0 := h0
  have ha1 : pivotA A 0 g 1 e ≠ 0 := h1
  have hb : IsBilateral (pivotA A 0 g) (pivotB B 0 g) e := ⟨⟨0,ha0⟩,⟨j,by rwa [H.pivotB_entry]⟩⟩
  exact (pure2_of_noSerial2 (H.noSerial g hg) (H.pair g hg) hb).1.elim ha0 ha1

theorem pure_or_zero_row {g e : J} (hg : ActiveZero A B g)
    (h0 : B e (1:Fin 3) - B e 0 * bx B g 0 ≠ 0)
    (h1 : B e (2:Fin 3) - B e 0 * bx B g 1 ≠ 0) :
    ∀ j : Fin 2, A j.succ e - ax A g j * A 0 e = 0 := by
  intro j
  by_contra hj
  have hb0 : pivotB B 0 g e 0 ≠ 0 := h0
  have hb1 : pivotB B 0 g e 1 ≠ 0 := h1
  have hb : IsBilateral (pivotA A 0 g) (pivotB B 0 g) e := ⟨⟨j,by rwa [H.pivotA_entry]⟩,⟨0,hb0⟩⟩
  exact (pure2_of_noSerial2 (H.noSerial g hg) (H.pair g hg) hb).2.elim hb0 hb1

theorem comp_cross {g e : J} (hg : ActiveZero A B g) (he : ActiveZero A B e)
    {i : Fin 2} (hi : ax A g i*bx B g i = -1) :
    (ax A e i-ax A g i)*(bx B e i-bx B g i)=0 := by
  have hz := H.comp_inactive hg hi e
  have ha := H.ax_mul he i
  have hb := H.bx_mul he i
  rw [←ha,←hb] at hz
  have hh : ((ax A e i-ax A g i)*(bx B e i-bx B g i))*(A 0 e * B e 0)=0 := by
    linear_combination hz
  exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero he.1 he.2)

theorem same_comp {g e : J} (hg : ActiveZero A B g) (he : ActiveZero A B e)
    {i : Fin 2} (hi : ax A g i*bx B g i = -1) (hei : ax A e i*bx B e i = -1) :
    ax A e i = ax A g i ∧ bx B e i = bx B g i := by
  have ha : ax A g i ≠ 0 := by intro h; rw [h,zero_mul] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  have hb : bx B g i ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  rcases mul_eq_zero.mp (H.comp_cross hg he hi) with h | h
  · have h' := sub_eq_zero.mp h
    refine ⟨h',mul_left_cancel₀ ha ?_⟩
    rw [h'] at hei
    exact hei.trans hi.symm
  · have h' := sub_eq_zero.mp h
    refine ⟨mul_right_cancel₀ hb ?_,h'⟩
    rw [h'] at hei
    exact hei.trans hi.symm

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.comp_inactive
#print axioms SerialFour.CharThree.ZeroStart.same_comp
