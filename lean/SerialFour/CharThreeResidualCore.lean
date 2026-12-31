import SerialFour.Pivot
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix

namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K]

/-- A literal compatible three-donor endpoint, ordered with the
first label specified; no aggregate nonsingularity is assumed. -/
def detA3 (A : Matrix (Fin 3) J K) (g h l : J) : K :=
  (A.submatrix id ![g,h,l]).det

def detB3 (B : Matrix J (Fin 3) K) (g h l : J) : K :=
  (B.submatrix ![g,h,l] id).det

def Compatible3 (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (g h l : J) : Prop :=
  detA3 A g h l ≠ 0 ∧ detB3 B g h l ≠ 0

def Viable3 (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) : Prop :=
  ∀ g, IsBilateral A B g → ∃ h l, Compatible3 A B g h l

/-- Literal first pivot followed by a serial compatible residual pair. -/
def Serial3 (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) : Prop :=
  ∃ i g, A i g ≠ 0 ∧ B g i ≠ 0 ∧ Serial2 (pivotA A i g) (pivotB B i g)

theorem detA3_formula (A : Matrix (Fin 3) J K) (g h l : J) :
    detA3 A g h l =
      A 0 g * (A 1 h*A 2 l-A 1 l*A 2 h) -
      A 0 h * (A 1 g*A 2 l-A 1 l*A 2 g) +
      A 0 l * (A 1 g*A 2 h-A 1 h*A 2 g) := by
  simp [detA3,Matrix.det_fin_three,Matrix.submatrix_apply] <;> ring

theorem detB3_formula (B : Matrix J (Fin 3) K) (g h l : J) :
    detB3 B g h l =
      B g 0 * (B h 1*B l 2-B h 2*B l 1) -
      B g 1 * (B h 0*B l 2-B h 2*B l 0) +
      B g 2 * (B h 0*B l 1-B h 1*B l 0) := by
  unfold detB3
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply] <;> ring

def sign3 (i : Fin 3) : K := if i=1 then -1 else 1

theorem sign3_ne (i : Fin 3) : sign3 (K:=K) i ≠ 0 := by
  unfold sign3
  split <;> simp

private theorem sa00 : (0:Fin 3).succAbove (0:Fin 2) = 1 := rfl
private theorem sa01 : (0:Fin 3).succAbove (1:Fin 2) = 2 := rfl
private theorem sa10 : (1:Fin 3).succAbove (0:Fin 2) = 0 := rfl
private theorem sa11 : (1:Fin 3).succAbove (1:Fin 2) = 2 := rfl
private theorem sa20 : (2:Fin 3).succAbove (0:Fin 2) = 0 := rfl
private theorem sa21 : (2:Fin 3).succAbove (1:Fin 2) = 1 := rfl

theorem detA3_pivot (A : Matrix (Fin 3) J K) (i : Fin 3) (g h l : J)
    (ha : A i g ≠ 0) :
    detA3 A g h l = sign3 i * A i g * detA2 (pivotA A i g) h l := by
  rw [detA3_formula]
  fin_cases i
  · change A 0 g ≠ 0 at ha
    simp [sign3,detA2,pivotA,sa00,sa01] <;> field_simp [ha] <;> ring
  · change A 1 g ≠ 0 at ha
    simp [sign3,detA2,pivotA,sa10,sa11] <;> field_simp [ha] <;> ring
  · change A 2 g ≠ 0 at ha
    simp [sign3,detA2,pivotA,sa20,sa21] <;> field_simp [ha] <;> ring

theorem detB3_pivot (B : Matrix J (Fin 3) K) (i : Fin 3) (g h l : J)
    (hb : B g i ≠ 0) :
    detB3 B g h l = sign3 i * B g i * detB2 (pivotB B i g) h l := by
  rw [detB3_formula]
  fin_cases i
  · change B g 0 ≠ 0 at hb
    simp [sign3,detB2,pivotB,sa00,sa01] <;> field_simp [hb] <;> ring
  · change B g 1 ≠ 0 at hb
    simp [sign3,detB2,pivotB,sa10,sa11] <;> field_simp [hb] <;> ring
  · change B g 2 ≠ 0 at hb
    simp [sign3,detB2,pivotB,sa20,sa21] <;> field_simp [hb] <;> ring

theorem compatible_pivot (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    {i : Fin 3} {g h l : J} (ha : A i g ≠ 0) (hb : B g i ≠ 0)
    (hC : Compatible3 A B g h l) :
    Compatible2 (pivotA A i g) (pivotB B i g) h l := by
  constructor
  · intro hz
    exact hC.1 (by rw [detA3_pivot A i g h l ha,hz,mul_zero])
  · intro hz
    exact hC.2 (by rw [detB3_pivot B i g h l hb,hz,mul_zero])

theorem no_pivot_serial2 {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
    (hNo : ¬Serial3 A B) {i : Fin 3} {g : J}
    (ha : A i g ≠ 0) (hb : B g i ≠ 0) :
    ¬Serial2 (pivotA A i g) (pivotB B i g) := by
  intro h
  exact hNo ⟨i,g,ha,hb,h⟩

/-- Every diagonal-active label is pure in a residual nonserial frame.
The diagonal at the opposite site of a genuine active donor vanishes
for each individual atom, not just after summation. -/
theorem residual_other_product_zero {A : Matrix (Fin 2) J K}
    {B : Matrix J (Fin 2) K} (hNo : ¬Serial2 A B)
    (hC : ∃ g h, Compatible2 A B g h) {i j : Fin 2}
    (hij : i ≠ j) {d : J} (ha : A i d ≠ 0) (hb : B d i ≠ 0) :
    ∀ e, A j e * B e j = 0 := by
  obtain ⟨g,h,hC⟩ := hC
  obtain ⟨x,y,hx,hy⟩ := offdiag_pair_of_noSerial2 hNo hC
  intro e
  by_contra he
  obtain ⟨heA,heB⟩ := mul_ne_zero_iff.mp he
  have hd := active2_diag_of_noSerial2 hNo hx hy ⟨i,ha,hb⟩
  have he' := active2_diag_of_noSerial2 hNo hx hy ⟨j,heA,heB⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · rcases hd with hd|hd <;> rcases he' with hp|hp
    · exact heA hp.2.1
    · apply hNo
      refine ⟨d,e,⟨?_,?_⟩,⟨0,ha,hb⟩⟩
      · simp [detA2,hd.2.1,hp.1,hd.1,hp.2.1]
      · simp [detB2,hd.2.2.2,hp.2.2.1,hd.2.2.1,hp.2.2.2]
    · exact ha hd.1
    · exact ha hd.1
  · rcases hd with hd|hd <;> rcases he' with hp|hp
    · exact ha hd.2.1
    · exact ha hd.2.1
    · apply hNo
      refine ⟨d,e,⟨?_,?_⟩,⟨1,ha,hb⟩⟩
      · simp [detA2,hd.1,hp.2.1,hp.1,hd.2.1]
      · simp [detB2,hd.2.2.1,hp.2.2.2,hp.2.2.1,hd.2.2.2]
    · exact heA hp.1
  · exact hij rfl

variable [Fintype J]

theorem residual_zero_diag {A : Matrix (Fin 2) J K} {B : Matrix J (Fin 2) K}
    (hNo : ¬Serial2 A B) (hC : ∃ g h, Compatible2 A B g h) :
    (A*B) 0 0 = 0 ∨ (A*B) 1 1 = 0 := by
  by_cases h0 : (A*B) 0 0 = 0
  · exact Or.inl h0
  · right
    obtain ⟨d,ha,hb⟩ := active2_of_diag_ne_zero 0 h0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun e _ => residual_other_product_zero hNo hC
      (by decide : (0:Fin 2) ≠ 1) ha hb e)

theorem residual_inactive_at_comp {A : Matrix (Fin 2) J K}
    {B : Matrix J (Fin 2) K} (hNo : ¬Serial2 A B)
    (hC : ∃ g h, Compatible2 A B g h) {i j : Fin 2} (hij : i ≠ j)
    (hj : (A*B) j j ≠ 0) (e : J) : A i e * B e i = 0 := by
  obtain ⟨d,ha,hb⟩ := active2_of_diag_ne_zero j hj
  exact residual_other_product_zero hNo hC hij.symm ha hb e

theorem arbitrary_pivot_product (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (i : Fin 3) (g : J) (j l : Fin 2) :
    (pivotA A i g * pivotB B i g) j l =
      (A*B) (i.succAbove j) (i.succAbove l) -
      (A (i.succAbove j) g / A i g)*(A*B) i (i.succAbove l) -
      (A*B) (i.succAbove j) i*(B g (i.succAbove l)/B g i) +
      (A (i.succAbove j) g/A i g)*(A*B) i i*(B g (i.succAbove l)/B g i) := by
  rw [pivotA_eq_left,pivotB_eq_right]
  have he : (pivotLeft A i g*A)*(B*pivotRight B i g) =
      (pivotLeft A i g*(A*B))*pivotRight B i g := by simp only [Matrix.mul_assoc]
  rw [he,mul_pivotRight_apply,pivotLeft_mul_apply,pivotLeft_mul_apply]
  ring

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.compatible_pivot
#print axioms SerialFour.CharThree.residual_zero_diag
#print axioms SerialFour.CharThree.arbitrary_pivot_product
