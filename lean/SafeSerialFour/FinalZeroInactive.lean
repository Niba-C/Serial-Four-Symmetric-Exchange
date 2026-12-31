import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalZeroCenters

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.FinalRanks
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def Inactive (d : J) : Prop := ∀ i,A i d*B d i=0

theorem inactive_of_not_active {d : J} (h : ¬IsActive A B d) : Inactive A B d := by
  intro i
  by_contra hn
  exact h ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩

theorem inactive_trace {d : J} (h : Inactive A B d) : (B*A) d d=0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm]
  exact h i

theorem inactive_T_product_zero {g d : J} (hd : Inactive A B d)
    (hT : pairTerm (B*A) g d=0) : (B*A) g d*(B*A) d g=0 := by
  unfold pairTerm at hT
  rw [inactive_trace A B hd,mul_zero,zero_sub,neg_eq_zero] at hT
  exact hT

structure ZD0 (d : J) : Prop where
  a0 : A 0 d=0
  a1 : A 1 d≠0
  a2 : A 2 d=A 1 d
  a3 : A 3 d= -A 1 d
  b0 : B d 0≠0
  b1 : B d 1=0
  b2 : B d 2=0
  b3 : B d 3=0
structure ZD1 (d : J) : Prop where
  a0 : A 0 d=0
  a1 : A 1 d≠0
  a2 : A 2 d=0
  a3 : A 3 d=0
  b0 : B d 0≠0
  b1 : B d 1=0
  b2 : B d 2= -B d 0
  b3 : B d 3= -B d 0
structure ZD2 (d : J) : Prop where
  a0 : A 0 d=0
  a1 : A 1 d=0
  a2 : A 2 d≠0
  a3 : A 3 d=0
  b0 : B d 0≠0
  b1 : B d 1= -B d 0
  b2 : B d 2=0
  b3 : B d 3= -B d 0

theorem ZC0.cross1 {g d : J} (h : ZC0 A B g) :
    (B*A) g d=B g 0*A 0 d+B g 1*(A 1 d-A 2 d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b2,h.b3]
  ring
theorem ZC0.cross2 {g d : J} (h : ZC0 A B g) :
    (B*A) d g=A 0 g*(B d 0+B d 3) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a1,h.a2,h.a3]
  ring
theorem ZC1.cross1 {g d : J} (h : ZC1 A B g) :
    (B*A) g d=B g 1*(A 1 d+A 3 d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0,h.b2,h.b3]
  ring
theorem ZC1.cross2 {g d : J} (h : ZC1 A B g) :
    (B*A) d g=A 1 g*(B d 0+B d 1+B d 2) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a2,h.a3]
  ring
theorem ZC2.cross1 {g d : J} (h : ZC2 A B g) :
    (B*A) g d=B g 2*(A 2 d+A 3 d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0,h.b1,h.b3]
  ring
theorem ZC2.cross2 {g d : J} (h : ZC2 A B g) :
    (B*A) d g=A 2 g*(B d 0+B d 1+B d 2) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a1,h.a3]
  ring
theorem ZC3.cross1 {g d : J} (h : ZC3 A B g) :
    (B*A) g d=B g 1*A 1 d+B g 2*A 2 d+B g 3*A 3 d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0]
theorem ZC3.cross2 {g d : J} (h : ZC3 A B g) :
    (B*A) d g=A 3 g*(B d 0+B d 3) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a1,h.a2]
  ring

theorem zero_inactive_class [SafeCharFour K] (hMin : MinimumFailure A B)
    {g0 g1 g2 g3 d : J} (h0 : ZC0 A B g0) (h1 : ZC1 A B g1) (h2 : ZC2 A B g2) (h3 : ZC3 A B g3)
    (hd : Inactive A B d) (hW : B d 0≠0) :
    ZD0 A B d∨ZD1 A B d∨ZD2 A B d := by
  have hx := (mul_eq_zero.mp (hd 0)).resolve_right hW
  have hprod := inactive_T_product_zero A B hd (h0.Tzero A B hMin hW)
  rw [h0.cross1 A B,h0.cross2 A B,hx,mul_zero,zero_add] at hprod
  by_cases hz : B d 0+B d 3=0
  · have hb3 : B d 3= -B d 0 := by linear_combination hz
    have hy := (mul_eq_zero.mp (hd 3)).resolve_right (hb3.symm ▸ neg_ne_zero.mpr hW)
    by_cases hu : A 1 d=0
    · have hv : A 2 d≠0 := by obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d; fin_cases i <;> simp_all
      have ht := (mul_eq_zero.mp (hd 2)).resolve_left hv
      have hh := inactive_T_product_zero A B hd (h2.Tzero A B hMin hv)
      rw [h2.cross1 A B,h2.cross2 A B,hy,add_zero,ht,add_zero] at hh
      have he := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2.b2 hv))).resolve_left h2.a2
      have hs : B d 1= -B d 0 := by linear_combination he
      exact Or.inr (Or.inr ⟨hx,hu,hv,hy,hW,hs,ht,hb3⟩)
    · have hs := (mul_eq_zero.mp (hd 1)).resolve_left hu
      have hh := inactive_T_product_zero A B hd (h1.Tzero A B hMin hu)
      rw [h1.cross1 A B,h1.cross2 A B,hy,add_zero,hs,add_zero] at hh
      have he := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h1.b1 hu))).resolve_left h1.a1
      have ht : B d 2= -B d 0 := by linear_combination he
      have hv := (mul_eq_zero.mp (hd 2)).resolve_right (ht.symm ▸ neg_ne_zero.mpr hW)
      exact Or.inr (Or.inl ⟨hx,hu,hv,hy,hW,hs,ht,hb3⟩)
  · have heq : A 1 d=A 2 d := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_right (mul_ne_zero h0.a0 hz))).resolve_left h0.b1)
    have hu : A 1 d≠0 := by
      intro hu
      have hv := heq.symm.trans hu
      have hy : A 3 d≠0 := by obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d; fin_cases i <;> simp_all
      have hb3 := (mul_eq_zero.mp (hd 3)).resolve_left hy
      have hT : pairTerm (B*A) g3 d≠0 := by
        unfold pairTerm
        rw [inactive_trace A B hd,mul_zero,zero_sub,neg_ne_zero,h3.cross1 A B,h3.cross2 A B,hu,hv,hb3]
        simp [h3.b3,hy,h3.a3,hW]
      obtain ⟨j,hp⟩ := center_row_partner A B hMin h3.center.1 hT hy
      have h1j : (1:Fin 4)=j := by by_contra hn; exact (hp.dRest 1 hn) hu
      have h2j : (2:Fin 4)=j := by by_contra hn; exact (hp.dRest 2 hn) hv
      exact (by decide : (1:Fin 4)≠2) (h1j.trans h2j.symm)
    have hv : A 2 d≠0 := by rwa [←heq]
    have hs := (mul_eq_zero.mp (hd 1)).resolve_left hu
    have ht := (mul_eq_zero.mp (hd 2)).resolve_left hv
    have hh := inactive_T_product_zero A B hd (h1.Tzero A B hMin hu)
    rw [h1.cross1 A B,h1.cross2 A B,hs,ht,add_zero,add_zero] at hh
    have hy : A 3 d= -A 1 d := by
      have he := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero h1.a1 hW))).resolve_left h1.b1
      linear_combination he
    have hb3 := (mul_eq_zero.mp (hd 3)).resolve_left (by rw [hy]; exact neg_ne_zero.mpr hu)
    exact Or.inl ⟨hx,hu,heq.symm,hy,hW,hs,ht,hb3⟩

#print axioms zero_inactive_class
end SafeSerialFour.FinalRanks
