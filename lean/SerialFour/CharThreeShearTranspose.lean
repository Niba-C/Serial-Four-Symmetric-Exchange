import SerialFour.CharThreeShearShapes

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

theorem compatible2_transpose_iff (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (g h : J) : Compatible2 B.transpose A.transpose g h ↔ Compatible2 A B g h := by
  have ha : detA2 B.transpose g h = detB2 B g h := by simp [detA2,detB2,Matrix.transpose_apply]; ring
  have hb : detB2 A.transpose g h = detA2 A g h := by simp [detA2,detB2,Matrix.transpose_apply]; ring
  unfold Compatible2
  rw [ha,hb,and_comm]

theorem serial2_transpose_iff (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) :
    Serial2 B.transpose A.transpose ↔ Serial2 A B := by
  constructor
  · rintro ⟨g,h,hC,i,ha,hb⟩
    exact ⟨g,h,(compatible2_transpose_iff A B g h).mp hC,i,hb,ha⟩
  · rintro ⟨g,h,hC,i,ha,hb⟩
    exact ⟨g,h,(compatible2_transpose_iff A B g h).mpr hC,i,hb,ha⟩

theorem pivotA_transpose (B : Matrix J (Fin 3) K) (i : Fin 3) (g : J) :
    pivotA B.transpose i g = (pivotB B i g).transpose := by
  ext j e
  simp [pivotA,pivotB,Matrix.transpose_apply,mul_comm]

theorem pivotB_transpose (A : Matrix (Fin 3) J K) (i : Fin 3) (g : J) :
    pivotB A.transpose i g = (pivotA A i g).transpose := by
  ext e j
  simp [pivotA,pivotB,Matrix.transpose_apply,mul_comm]

theorem serial3_transpose_iff (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) :
    Serial3 B.transpose A.transpose ↔ Serial3 A B := by
  constructor
  · rintro ⟨i,g,ha,hb,h⟩
    rw [pivotA_transpose,pivotB_transpose,serial2_transpose_iff] at h
    exact ⟨i,g,hb,ha,h⟩
  · rintro ⟨i,g,ha,hb,h⟩
    refine ⟨i,g,hb,ha,?_⟩
    rw [pivotA_transpose,pivotB_transpose,serial2_transpose_iff]
    exact h

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

theorem transpose : ZeroStart B.transpose A.transpose := by
  constructor
  · rw [←Matrix.transpose_mul,H.identity,Matrix.transpose_one]
  · intro d
    simpa [donorTrace,Matrix.transpose_apply,mul_comm] using H.trace d
  · intro g hg
    obtain ⟨h,l,hC⟩ := H.pair g ⟨hg.2,hg.1⟩
    refine ⟨h,l,?_⟩
    rw [pivotA_transpose,pivotB_transpose,compatible2_transpose_iff]
    exact hC
  · intro g hg
    rw [pivotA_transpose,pivotB_transpose,serial2_transpose_iff]
    exact H.noSerial g ⟨hg.2,hg.1⟩

end ZeroStart

namespace FourTypes
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
variable {x v y w : K} (T : FourTypes A B x v y w)
include T

theorem transpose : FourTypes B.transpose A.transpose y w x v := by
  constructor
  · simpa [mul_comm] using T.xy
  · simpa [mul_comm] using T.vw
  · intro d hd
    rcases T.classify d ⟨hd.2,hd.1⟩ with h|h|h|h
    · exact Or.inr (Or.inl ⟨hd,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩)
    · exact Or.inl ⟨hd,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hd,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hd,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩))
  · obtain ⟨d,h|h⟩ := T.first
    · exact ⟨d,Or.inr ⟨⟨h.1.2,h.1.1⟩,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩
    · exact ⟨d,Or.inl ⟨⟨h.1.2,h.1.1⟩,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩
  · obtain ⟨d,h|h⟩ := T.second
    · exact ⟨d,Or.inr ⟨⟨h.1.2,h.1.1⟩,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩
    · exact ⟨d,Or.inl ⟨⟨h.1.2,h.1.1⟩,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩⟩

end FourTypes

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

theorem four_types : ∃ x v y w : K, FourTypes A B x v y w := by
  obtain ⟨g,e,hg,he,hgi,hei⟩ := H.both_comp
  have hgo := H.comp_other hg (by decide : (0:Fin 2)≠1) hgi
  rcases mul_eq_zero.mp hgo with hza|hzb
  · exact H.four_types_of_row_extra hg he hgi hei hza
  · obtain ⟨x,v,y,w,T⟩ := H.transpose.four_types_of_row_extra
      (show ActiveZero B.transpose A.transpose g from ⟨hg.2,hg.1⟩)
      (show ActiveZero B.transpose A.transpose e from ⟨he.2,he.1⟩)
      (by change bx B g 0*ax A g 0 = -1; rw [mul_comm,hgi])
      (by change bx B e 1*ax A e 1 = -1; rw [mul_comm,hei])
      (show ax B.transpose g 1=0 from hzb)
    exact ⟨y,w,x,v,by simpa only [Matrix.transpose_transpose] using T.transpose⟩

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.four_types
