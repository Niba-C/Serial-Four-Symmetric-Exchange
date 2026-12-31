import SerialFour.CharThreeShearBoth

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

/-- Active normalized shapes, with coordinate scales left arbitrary. -/
def shapeA (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (g : J) : Prop :=
  ActiveZero A B g ∧ ax A g 0=x ∧ ax A g 1=0 ∧ bx B g 0=y ∧ bx B g 1=w

def shapeB (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (g : J) : Prop :=
  ActiveZero A B g ∧ ax A g 0=x ∧ ax A g 1=v ∧ bx B g 0=y ∧ bx B g 1=0

def shapeC (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (g : J) : Prop :=
  ActiveZero A B g ∧ ax A g 0=x ∧ ax A g 1=v ∧ bx B g 0=0 ∧ bx B g 1=w

def shapeD (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (g : J) : Prop :=
  ActiveZero A B g ∧ ax A g 0=0 ∧ ax A g 1=v ∧ bx B g 0=y ∧ bx B g 1=w

structure FourTypes (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) : Prop where
  xy : x*y = -1
  vw : v*w = -1
  classify : ∀ d, ActiveZero A B d →
    shapeA A B x v y w d ∨ shapeB A B x v y w d ∨
      shapeC A B x v y w d ∨ shapeD A B x v y w d
  first : ∃ d, shapeA A B x v y w d ∨ shapeB A B x v y w d
  second : ∃ d, shapeC A B x v y w d ∨ shapeD A B x v y w d

namespace FourTypes
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
variable {x v y w : K} (T : FourTypes A B x v y w)
include T

theorem xn : x ≠ 0 := by intro h; have hh:=T.xy; rw [h,zero_mul] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm
theorem yn : y ≠ 0 := by intro h; have hh:=T.xy; rw [h,mul_zero] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm
theorem vn : v ≠ 0 := by intro h; have hh:=T.vw; rw [h,zero_mul] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm
theorem wn : w ≠ 0 := by intro h; have hh:=T.vw; rw [h,mul_zero] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm

end FourTypes

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

/-- The two compensation types force exactly four possible normalized
shapes once a comp-0 pivot has its off-compensation column zero. -/
theorem four_types_of_row_extra {g e : J}
    (hg : ActiveZero A B g) (he : ActiveZero A B e)
    (hgi : ax A g 0*bx B g 0 = -1) (hei : ax A e 1*bx B e 1 = -1)
    (hgZ : ax A g 1=0) :
    ∃ x v y w : K, FourTypes A B x v y w := by
  let x := ax A g 0
  let y := bx B g 0
  let v := ax A e 1
  let w := bx B g 1
  have hxy : x*y = -1 := hgi
  have hven : v ≠ 0 := by
    intro hz
    change ax A e 1=0 at hz
    rw [hz,zero_mul] at hei
    exact (neg_ne_zero.mpr one_ne_zero) hei.symm
  have hwe : bx B e 1=w := by
    have hcross := H.comp_cross he hg hei
    rw [hgZ,zero_sub] at hcross
    have hne : -ax A e 1 ≠ 0 := neg_ne_zero.mpr hven
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hne)
    exact hh.symm
  have hvw : v*w = -1 := by
    change ax A e 1*w = -1
    rw [←hwe]
    exact hei
  have hxn : x≠0 := by intro h; rw [h,zero_mul] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hyn : y≠0 := by intro h; rw [h,mul_zero] at hxy; exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  have hwn : w≠0 := by intro h; rw [h,mul_zero] at hvw; exact (neg_ne_zero.mpr one_ne_zero) hvw.symm
  have hClass (d : J) (hd : ActiveZero A B d) :
      shapeA A B x v y w d ∨ shapeB A B x v y w d ∨
        shapeC A B x v y w d ∨ shapeD A B x v y w d := by
    rcases H.comp hd with hc|hc
    · have heq := H.same_comp hg hd hgi hc.1
      have hax : ax A d 0=x := heq.1
      have hbx : bx B d 0=y := heq.2
      have hcross := H.comp_cross he hd hei
      change (ax A d 1-v)*(bx B d 1-bx B e 1)=0 at hcross
      rw [hwe] at hcross
      rcases mul_eq_zero.mp hcross with hh|hh
      · have ha := sub_eq_zero.mp hh
        have hb : bx B d 1=0 := (mul_eq_zero.mp hc.2).resolve_left (by rw [ha]; exact hven)
        exact Or.inr (Or.inl ⟨hd,hax,ha,hbx,hb⟩)
      · have hb := sub_eq_zero.mp hh
        have ha : ax A d 1=0 := (mul_eq_zero.mp hc.2).resolve_right (by rw [hb]; exact hwn)
        exact Or.inl ⟨hd,hax,ha,hbx,hb⟩
    · have heq := H.same_comp he hd hei hc.2
      have hax : ax A d 1=v := heq.1
      have hbx : bx B d 1=w := heq.2.trans hwe
      have hcross := H.comp_cross hg hd hgi
      change (ax A d 0-x)*(bx B d 0-y)=0 at hcross
      rcases mul_eq_zero.mp hcross with hh|hh
      · have ha := sub_eq_zero.mp hh
        have hb : bx B d 0=0 := (mul_eq_zero.mp hc.1).resolve_left (by rw [ha]; exact hxn)
        exact Or.inr (Or.inr (Or.inl ⟨hd,ha,hax,hb,hbx⟩))
      · have hb := sub_eq_zero.mp hh
        have ha : ax A d 0=0 := (mul_eq_zero.mp hc.1).resolve_right (by rw [hb]; exact hyn)
        exact Or.inr (Or.inr (Or.inr ⟨hd,ha,hax,hb,hbx⟩))
  refine ⟨x,v,y,w,⟨hxy,hvw,hClass,?_,?_⟩⟩
  · exact ⟨g,Or.inl ⟨hg,rfl,hgZ,rfl,rfl⟩⟩
  · rcases hClass e he with h|h|h|h
    · exact False.elim (by have hh:=hei; rw [h.2.2.1,zero_mul] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm)
    · exact False.elim (by have hh:=hei; rw [h.2.2.2.2,mul_zero] at hh; exact (neg_ne_zero.mpr one_ne_zero) hh.symm)
    · exact ⟨e,Or.inl h⟩
    · exact ⟨e,Or.inr h⟩

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.four_types_of_row_extra
