import SafeSerialFour.PairArithmetic
import SafeSerialFour.PairQuotient
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type*} [Field K]

namespace PairData

def Kernel (C : PairData K) (U : Matrix (Fin 2) (Fin 4) K)
    (V : Matrix (Fin 4) (Fin 2) K) : Prop :=
  U.mulVec C.a = 0 ∧ U.mulVec C.c = 0 ∧ Matrix.vecMul C.b V = 0 ∧
    Matrix.vecMul C.d V = 0

def Complements (C : PairData K) (U : Matrix (Fin 2) (Fin 4) K)
    (V : Matrix (Fin 4) (Fin 2) K) : Prop :=
  ∀ (i j k l : Fin 4), i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    (C.pairWeight i j ≠ 0 ↔ Compatible2 U V k l)

theorem pairWeight_symm (C : PairData K) (i j : Fin 4) :
    C.pairWeight i j = C.pairWeight j i := by
  unfold pairWeight minorA minorB
  ring

theorem reach_symm {C : PairData K} {i j} : C.Reach i j ↔ C.Reach j i := by
  unfold Reach
  rw [C.pairWeight_symm i j,or_comm]

theorem reach_ne {C : PairData K} {i j} (h : C.Reach i j) : i ≠ j := by
  intro he
  subst j
  exact h.1 (by unfold pairWeight minorA; rw [mul_comm (C.a i) (C.c i),sub_self,zero_mul])

theorem compatible_of_cross {U : Matrix (Fin 2) (Fin 4) K}
    {V : Matrix (Fin 4) (Fin 2) K} {i j}
    (hi : U 1 i ≠ 0 ∧ V i 0 ≠ 0) (hj : Off01 U V j) :
    Compatible2 U V i j := by
  constructor
  · simp [detA2,hj.2.1,hi.1,hj.1]
  · simp [detB2,hj.2.2.1,hi.2,hj.2.2.2]

structure UniqueChart (C : PairData K) (U : Matrix (Fin 2) (Fin 4) K)
    (V : Matrix (Fin 4) (Fin 2) K) : Prop where
  kernel : C.Kernel U V
  comp : C.Complements U V
  off2 : Off01 U V 2
  off3 : Off10 U V 3
  tri : (U*V) 1 0 = 0
  det : (U*V).det ≠ 0
  cross0 : U 1 0 * V 0 0 ≠ 0
  reach01 : C.Reach 0 1
  unique : ∀ i j, C.Reach i j → (i=0∧j=1)∨(i=1∧j=0)

variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

namespace UniqueChart

variable (H : UniqueChart C U V)
include H

theorem diag0 : (U*V) 0 0 ≠ 0 := by
  have h := H.det
  rw [Matrix.det_fin_two,H.tri,mul_zero,sub_zero] at h
  exact (mul_ne_zero_iff.mp h).1

theorem diag1 : (U*V) 1 1 ≠ 0 := by
  have h := H.det
  rw [Matrix.det_fin_two,H.tri,mul_zero,sub_zero] at h
  exact (mul_ne_zero_iff.mp h).2

theorem inactive13 : ¬ C.Active 1 ∧ ¬ C.Active 3 := by
  have hc := compatible_of_cross (mul_ne_zero_iff.mp H.cross0) H.off2
  have hw := (H.comp 1 3 0 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr hc
  have hn : ¬ C.Reach 1 3 := by
    intro h
    have hh := H.unique 1 3 h
    omega
  exact ⟨fun h => hn ⟨hw,Or.inl h⟩, fun h => hn ⟨hw,Or.inr h⟩⟩

theorem active0 : C.Active 0 := H.reach01.2.resolve_right H.inactive13.1

theorem cross1_zero : U 1 1 * V 1 0 = 0 := by
  by_contra hh
  have hc := compatible_of_cross (mul_ne_zero_iff.mp hh) H.off2
  have hw := (H.comp 0 3 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr hc
  have h := H.unique 0 3 ⟨hw,Or.inl H.active0⟩
  omega

theorem col0 (x : Fin 4 → K) (hx : U.mulVec x = 0) :
    U 0 0*x 0+U 0 1*x 1+U 0 2*x 2 = 0 := by
  have hh := congrFun hx 0
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four,H.off3.1] using hh

theorem col1 (x : Fin 4 → K) (hx : U.mulVec x = 0) :
    U 1 0*x 0+U 1 1*x 1+U 1 3*x 3 = 0 := by
  have hh := congrFun hx 1
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,H.off2.2.1] using hh

theorem row0 (y : Fin 4 → K) (hy : Matrix.vecMul y V = 0) :
    y 0*V 0 0+y 1*V 1 0+y 3*V 3 0 = 0 := by
  have hh := congrFun hy 0
  simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,H.off2.2.2.1] using hh

theorem row1 (y : Fin 4 → K) (hy : Matrix.vecMul y V = 0) :
    y 0*V 0 1+y 1*V 1 1+y 2*V 2 1 = 0 := by
  have hh := congrFun hy 1
  simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,H.off3.2.2.2] using hh

theorem minorA02 :
    U 0 2 * C.minorA 0 2 = -U 0 1 * C.minorA 0 1 := by
  have ha := H.col0 C.a H.kernel.1
  have hc := H.col0 C.c H.kernel.2.1
  unfold minorA
  linear_combination C.a 0 * hc - C.c 0 * ha

theorem minorA12 :
    U 0 2 * C.minorA 1 2 = U 0 0 * C.minorA 0 1 := by
  have ha := H.col0 C.a H.kernel.1
  have hc := H.col0 C.c H.kernel.2.1
  unfold minorA
  linear_combination C.a 1 * hc - C.c 1 * ha

theorem minorB02 :
    V 2 1 * C.minorB 0 2 = -V 1 1 * C.minorB 0 1 := by
  have hb := H.row1 C.b H.kernel.2.2.1
  have hd := H.row1 C.d H.kernel.2.2.2
  unfold minorB
  linear_combination C.b 0 * hd - C.d 0 * hb

theorem minorB12 :
    V 2 1 * C.minorB 1 2 = V 0 1 * C.minorB 0 1 := by
  have hb := H.row1 C.b H.kernel.2.2.1
  have hd := H.row1 C.d H.kernel.2.2.2
  unfold minorB
  linear_combination C.b 1 * hd - C.d 1 * hb

theorem weight02_eq :
    U 0 2 * V 2 1 * C.pairWeight 0 2 = U 0 1 * V 1 1 * C.pairWeight 0 1 := by
  calc
    _ = (U 0 2 * C.minorA 0 2) * (V 2 1 * C.minorB 0 2) := by unfold pairWeight; ring
    _ = _ := by rw [H.minorA02,H.minorB02]; unfold pairWeight; ring

theorem weight12_eq :
    U 0 2 * V 2 1 * C.pairWeight 1 2 = U 0 0 * V 0 1 * C.pairWeight 0 1 := by
  calc
    _ = (U 0 2 * C.minorA 1 2) * (V 2 1 * C.minorB 1 2) := by unfold pairWeight; ring
    _ = _ := by rw [H.minorA12,H.minorB12]; unfold pairWeight; ring

theorem inactive2_of_bzero (hb : U 1 1 = 0) : ¬ C.Active 2 := by
  intro ha
  have hw02 : C.pairWeight 0 2 = 0 := by
    by_contra hh
    have hh' := H.unique 0 2 ⟨hh,Or.inr ha⟩
    omega
  have hw12 : C.pairWeight 1 2 = 0 := by
    by_contra hh
    have hh' := H.unique 1 2 ⟨hh,Or.inr ha⟩
    omega
  have hprod02 : U 0 1 * V 1 1 * C.pairWeight 0 1 = 0 := by
    simpa only [hw02,mul_zero] using H.weight02_eq.symm
  have hprod12 : U 0 0 * V 0 1 * C.pairWeight 0 1 = 0 := by
    simpa only [hw12,mul_zero] using H.weight12_eq.symm
  have hd1 : V 0 1 ≠ 0 := by
    have hh := H.diag1
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hb,H.off2.2.1,H.off3.2.2.2,
      (mul_ne_zero_iff.mp H.cross0).1] using hh
  have hA0 : U 0 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod12).resolve_right H.reach01.1)).resolve_right hd1
  have ha1c1 : U 0 1 * V 1 0 ≠ 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hA0,H.off2.2.2.1,H.off3.1] using H.diag0
  obtain ⟨ha1,hc1⟩ := mul_ne_zero_iff.mp ha1c1
  have hd2 : V 1 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod02).resolve_right H.reach01.1)).resolve_left ha1
  have hc : Compatible2 U V 0 1 := by
    constructor
    · simp [detA2,hA0,hb,ha1,(mul_ne_zero_iff.mp H.cross0).1]
    · simp [detB2,hd2,hc1,hd1]
  have hw := (H.comp 2 3 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr hc
  have hh := H.unique 2 3 ⟨hw,Or.inl ha⟩
  omega

theorem active_atom_bzero (hbz : U 1 1 = 0) (x y : Fin 4 → K)
    (hx : U.mulVec x = 0) (hy : Matrix.vecMul y V = 0)
    (hA : x 0 * y 0 ≠ 0) (h1 : x 1 * y 1 = 0) (h3 : x 3 * y 3 = 0) :
    x 1 = 0 ∧ y 1 ≠ 0 ∧ x 3 ≠ 0 ∧ y 3 = 0 := by
  obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp hA
  have hxc := H.col1 x hx
  have hyc := H.row0 y hy
  have hx3 : x 3 ≠ 0 := by
    intro he
    exact mul_ne_zero (mul_ne_zero_iff.mp H.cross0).1 hx0 (by simpa [hbz,he] using hxc)
  have hy3 := (mul_eq_zero.mp h3).resolve_left hx3
  have hy1 : y 1 ≠ 0 := by
    intro he
    exact mul_ne_zero hy0 (mul_ne_zero_iff.mp H.cross0).2 (by simpa [he,hy3] using hyc)
  exact ⟨(mul_eq_zero.mp h1).resolve_right hy1,hy1,hx3,hy3⟩

theorem unique_activity_of_bzero (hbz : U 1 1 = 0) :
    (C.alpha 0 ≠ 0 ∧ ∀ i, C.beta i = 0) ∨
      (C.beta 0 ≠ 0 ∧ ∀ i, C.alpha i = 0) := by
  obtain ⟨ha1,hb1⟩ := notActive_iff.mp H.inactive13.1
  obtain ⟨ha2,hb2⟩ := notActive_iff.mp (H.inactive2_of_bzero hbz)
  obtain ⟨ha3,hb3⟩ := notActive_iff.mp H.inactive13.2
  have hnot : ¬ (C.alpha 0 ≠ 0 ∧ C.beta 0 ≠ 0) := by
    intro hh
    have h1 := H.active_atom_bzero hbz C.a C.b H.kernel.1 H.kernel.2.2.1 hh.1 ha1 ha3
    have h2 := H.active_atom_bzero hbz C.c C.d H.kernel.2.1 H.kernel.2.2.2 hh.2 hb1 hb3
    exact H.reach01.1 (by simp [pairWeight,minorA,h1.1,h2.1])
  rcases H.active0 with h | h
  · left
    refine ⟨h,?_⟩
    intro i
    fin_cases i
    · by_contra hh
      exact hnot ⟨h,hh⟩
    · exact hb1
    · exact hb2
    · exact hb3
  · right
    refine ⟨h,?_⟩
    intro i
    fin_cases i
    · by_contra hh
      exact hnot ⟨hh,h⟩
    · exact ha1
    · exact ha2
    · exact ha3

/-- The exact support pattern and the cancellation of the two paired minor products. -/
theorem support_of_bzero_activeA (hbz : U 1 1 = 0) (hact : C.alpha 0 ≠ 0) :
    C.a 0 ≠ 0 ∧ C.a 1 = 0 ∧ C.a 2 ≠ 0 ∧ C.a 3 ≠ 0 ∧
    C.b 0 ≠ 0 ∧ C.b 1 ≠ 0 ∧ C.b 2 = 0 ∧ C.b 3 = 0 ∧
    C.c 0 = 0 ∧ C.c 1 ≠ 0 ∧ C.c 2 = 0 ∧ C.c 3 = 0 ∧
    C.d 0 ≠ 0 ∧ C.d 1 = 0 ∧ C.d 2 ≠ 0 ∧ C.d 3 ≠ 0 ∧
    C.pairWeight 0 1 + C.pairWeight 1 3 = 0 := by
  have hbAll : ∀ i, C.beta i = 0 := by
    rcases H.unique_activity_of_bzero hbz with hh | hh
    · exact hh.2
    · exact False.elim (hact (hh.2 0))
  have ha0 := (mul_ne_zero_iff.mp hact).1
  have hb0 := (mul_ne_zero_iff.mp hact).2
  have ha1z := (notActive_iff.mp H.inactive13.1).1
  have ha2z := (notActive_iff.mp (H.inactive2_of_bzero hbz)).1
  have ha3z := (notActive_iff.mp H.inactive13.2).1
  obtain ⟨ha1,hb1,ha3,hb3⟩ :=
    H.active_atom_bzero hbz C.a C.b H.kernel.1 H.kernel.2.2.1 hact ha1z ha3z
  have hc1 : C.c 1 ≠ 0 := by
    intro he
    exact H.reach01.1 (by simp [pairWeight,minorA,ha1,he])
  have hd1 : C.d 1 = 0 := (mul_eq_zero.mp (hbAll 1)).resolve_left hc1
  have hd0 : C.d 0 ≠ 0 := by
    intro he
    exact H.reach01.1 (by simp [pairWeight,minorB,hd1,he])
  have hrd0 := H.row0 C.d H.kernel.2.2.2
  have hd3 : C.d 3 ≠ 0 := by
    intro he
    exact mul_ne_zero hd0 (mul_ne_zero_iff.mp H.cross0).2 (by simpa [hd1,he] using hrd0)
  have hc3 : C.c 3 = 0 := (mul_eq_zero.mp (hbAll 3)).resolve_right hd3
  have hcc1 := H.col1 C.c H.kernel.2.1
  have hc0 : C.c 0 = 0 := (mul_eq_zero.mp (by simpa [hbz,hc3] using hcc1)).resolve_left
    (mul_ne_zero_iff.mp H.cross0).1
  have hV01 : V 0 1 ≠ 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hbz,H.off2.2.1,H.off3.2.2.2,
      (mul_ne_zero_iff.mp H.cross0).1] using H.diag1
  have hrd1 := H.row1 C.d H.kernel.2.2.2
  have hd2 : C.d 2 ≠ 0 := by
    intro he
    exact mul_ne_zero hd0 hV01 (by simpa [hd1,he] using hrd1)
  have hc2 : C.c 2 = 0 := (mul_eq_zero.mp (hbAll 2)).resolve_right hd2
  have hcc0 := H.col0 C.c H.kernel.2.1
  have hU01 : U 0 1 = 0 := (mul_eq_zero.mp (by simpa [hc0,hc2] using hcc0)).resolve_right hc1
  have hU00 : U 0 0 ≠ 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hU01,H.off2.2.2.1,H.off3.1,
      (mul_ne_zero_iff.mp H.cross0).2] using H.diag0
  have hca0 := H.col0 C.a H.kernel.1
  have ha2 : C.a 2 ≠ 0 := by
    intro he
    exact mul_ne_zero hU00 ha0 (by simpa [hU01,he] using hca0)
  have hb2 : C.b 2 = 0 := (mul_eq_zero.mp ha2z).resolve_left ha2
  have hca1 := H.col1 C.a H.kernel.1
  have heA : U 1 3 * C.a 3 = -(U 1 0 * C.a 0) := by
    have hh : U 1 0 * C.a 0 + U 1 3 * C.a 3 = 0 := by simpa [hbz] using hca1
    linear_combination hh
  have heB : V 3 0 * C.d 3 = -(V 0 0 * C.d 0) := by
    have hh : C.d 0 * V 0 0 + C.d 3 * V 3 0 = 0 := by simpa [hd1] using hrd0
    linear_combination hh
  have heT : U 1 3 * V 3 0 = -(U 1 0 * V 0 0) := by
    have hh : U 1 0 * V 0 0 + U 1 3 * V 3 0 = 0 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_four,hbz,H.off2.2.1] using H.tri
    linear_combination hh
  have hcancel : C.a 3 * C.d 3 + C.a 0 * C.d 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero H.off3.2.1 H.off3.2.2.1)
    rw [mul_zero]
    calc
      _ = (U 1 3 * C.a 3) * (V 3 0 * C.d 3) + U 1 3 * V 3 0 * (C.a 0 * C.d 0) := by ring
      _ = 0 := by rw [heA,heB,heT]; ring
  refine ⟨ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3,hc0,hc1,hc2,hc3,hd0,hd1,hd2,hd3,?_⟩
  unfold pairWeight minorA minorB
  rw [ha1,hc0,hc3,hd1,hb3]
  linear_combination - (C.b 1 * C.c 1) * hcancel

end UniqueChart
end PairData
end
end SafeSerialFour

#print axioms SafeSerialFour.PairData.UniqueChart.inactive2_of_bzero
#print axioms SafeSerialFour.PairData.UniqueChart.unique_activity_of_bzero
#print axioms SafeSerialFour.PairData.UniqueChart.support_of_bzero_activeA
