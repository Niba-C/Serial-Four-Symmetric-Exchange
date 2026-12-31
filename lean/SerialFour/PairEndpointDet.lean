import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.PairEndpoint
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
namespace PairEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J}
variable (E : PairEndpoint A B g h)

def front4 (i : Fin 2) : Fin 4 := Fin.castAdd 2 i

def frontVec (w : Fin 4 → K) : Fin 2 → K := fun i => w (front4 i)
def tailVec (v : Fin 2 → K) : Fin 4 → K := ![0,0,v 0,v 1]

theorem UV_det_ne_zero (hT : pairTerm (B*A) g h ≠ 0) : (E.U*E.V).det ≠ 0 := by
  intro hn
  obtain ⟨z,hz,hUV⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  let x := E.V.mulVec z
  let y := E.leftInv.mulVec x
  have hU : E.U.mulVec x = 0 := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec]
    exact hUV
  have hy2 : y 2 = 0 := congrFun hU 0
  have hy3 : y 3 = 0 := congrFun hU 1
  have hx : (A.submatrix id E.f).mulVec y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec,E.inv_left,Matrix.one_mulVec]
  have hx' : x = E.rightInv.mulVec (tailVec z) := by
    funext i
    simp [x,V,tailVec,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_two,tail4]
  have hBx : (B.submatrix E.f id).mulVec x = tailVec z := by
    rw [hx',Matrix.mulVec_mulVec,E.right_inv,Matrix.one_mulVec]
  let P := (B*A).submatrix E.f E.f
  have hP : P.mulVec y = tailVec z := by
    have he : P = (B.submatrix E.f id)*(A.submatrix id E.f) := rfl
    rw [he,←Matrix.mulVec_mulVec,hx,hBx]
  let C := P.submatrix front4 front4
  have hCdet : C.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change (B*A) (E.f 0) (E.f 0) * (B*A) (E.f 1) (E.f 1) -
      (B*A) (E.f 0) (E.f 1) * (B*A) (E.f 1) (E.f 0) ≠ 0
    simpa only [E.first,E.second,pairTerm] using hT
  have hCy : C.mulVec (frontVec y) = 0 := by
    funext i
    have hh := congrFun hP (front4 i)
    fin_cases i
    · change (∑ j, C 0 j * frontVec y j) = 0
      simpa [P,C,front4,frontVec,tailVec,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
        Fin.sum_univ_two,hy2,hy3] using hh
    · change (∑ j, C 1 j * frontVec y j) = 0
      simpa [P,C,front4,frontVec,tailVec,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
        Fin.sum_univ_two,hy2,hy3] using hh
  have hyF : frontVec y = 0 := by
    by_contra hne
    exact hCdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,hne,hCy⟩)
  have hy0 : y 0 = 0 := congrFun hyF 0
  have hy1 : y 1 = 0 := congrFun hyF 1
  have hy : y = 0 := by
    funext i
    fin_cases i
    · exact hy0
    · exact hy1
    · exact hy2
    · exact hy3
  have htail : tailVec z = 0 := by
    rw [←hP,hy,Matrix.mulVec_zero]
  apply hz
  funext i
  fin_cases i
  · exact congrFun htail 2
  · exact congrFun htail 3

theorem leftInv_det : E.leftInv.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse E.inv_left
theorem rightInv_det : E.rightInv.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse E.right_inv

theorem normalized_fourA (x y : Fin 4→K) :
    E.leftInv * fourCols (fun i => A i g) (fun i => A i h) x y =
      fourCols (basisVec 0) (basisVec 1) (E.leftInv.mulVec x) (E.leftInv.mulVec y) := by
  rw [fourCols_mul]
  have h0 : E.leftInv.mulVec (fun i => A i g) = basisVec 0 := by
    simpa only [E.first] using E.left_on 0
  have h1 : E.leftInv.mulVec (fun i => A i h) = basisVec 1 := by
    simpa only [E.second] using E.left_on 1
  rw [h0,h1]

theorem normalized_fourB (x y : Fin 4→K) :
    E.rightInv.transpose * fourCols (fun i => B g i) (fun i => B h i) x y =
      fourCols (basisVec 0) (basisVec 1) (E.rightInv.transpose.mulVec x)
        (E.rightInv.transpose.mulVec y) := by
  rw [fourCols_mul]
  have h0 : E.rightInv.transpose.mulVec (fun i => B g i) = basisVec 0 := by
    simpa only [Matrix.mulVec_transpose,E.first] using E.right_on 0
  have h1 : E.rightInv.transpose.mulVec (fun i => B h i) = basisVec 1 := by
    simpa only [Matrix.mulVec_transpose,E.second] using E.right_on 1
  rw [h0,h1]

/-- Full determinant of appended original columns versus actual projected pair. -/
theorem fourA_ne_zero (x y : Fin 4→K) :
    (fourCols (fun i => A i g) (fun i => A i h) x y).det ≠ 0 ↔
      E.U.mulVec x 0 * E.U.mulVec y 1 - E.U.mulVec y 0 * E.U.mulVec x 1 ≠ 0 := by
  have hh := congrArg Matrix.det (E.normalized_fourA x y)
  rw [Matrix.det_mul,det_first_two] at hh
  constructor
  · intro h
    exact hh ▸ mul_ne_zero E.leftInv_det h
  · intro h hz
    apply h
    rw [hz,mul_zero] at hh
    exact hh.symm

theorem fourB_ne_zero (x y : Fin 4→K) :
    (fourCols (fun i => B g i) (fun i => B h i) x y).det ≠ 0 ↔
      (Matrix.vecMul x E.V) 0 * (Matrix.vecMul y E.V) 1 -
      (Matrix.vecMul x E.V) 1 * (Matrix.vecMul y E.V) 0 ≠ 0 := by
  have hh := congrArg Matrix.det (E.normalized_fourB x y)
  rw [Matrix.det_mul,Matrix.det_transpose,det_first_two] at hh
  have hh' : E.rightInv.det * (fourCols (fun i => B g i) (fun i => B h i) x y).det =
      (Matrix.vecMul x E.V) 0 * (Matrix.vecMul y E.V) 1 -
      (Matrix.vecMul x E.V) 1 * (Matrix.vecMul y E.V) 0 := by
    rw [hh,Matrix.mulVec_transpose,Matrix.mulVec_transpose]
    change (Matrix.vecMul x E.rightInv) 2 * (Matrix.vecMul y E.rightInv) 3 -
      (Matrix.vecMul y E.rightInv) 2 * (Matrix.vecMul x E.rightInv) 3 =
      (Matrix.vecMul x E.rightInv) 2 * (Matrix.vecMul y E.rightInv) 3 -
      (Matrix.vecMul x E.rightInv) 3 * (Matrix.vecMul y E.rightInv) 2
    ring
  constructor
  · intro h
    exact hh' ▸ mul_ne_zero E.rightInv_det h
  · intro h hz
    rw [hz,mul_zero] at hh'
    exact h hh'.symm

theorem U_mulVec_basis (i : Fin 4) (k : Fin 2) :
    E.U.mulVec (basisVec i) k = E.U k i := by
  change (∑ j, E.U k j * (if j=i then 1 else 0)) = _
  simp

theorem V_vecMul_basis (i : Fin 4) (k : Fin 2) :
    (Matrix.vecMul (basisVec i) E.V) k = E.V i k := by
  change (∑ j, (if j=i then 1 else 0) * E.V j k) = _
  simp

theorem complementary_tests [CharP K 3] : (framePair A B g h).Complements E.U E.V := by
  intro i j k l hij hik hil hjk hjl hkl
  have ha := E.fourA_ne_zero (basisVec k) (basisVec l)
  have hb := E.fourB_ne_zero (basisVec k) (basisVec l)
  simp only [E.U_mulVec_basis,E.V_vecMul_basis] at ha hb
  have ha' := fourCols_external_two_ne_zero (fun i => A i g) (fun i => A i h)
      hij hik hil hjk hjl hkl
  have hb' := fourCols_external_two_ne_zero (fun i => B g i) (fun i => B h i)
      hij hik hil hjk hjl hkl
  unfold PairData.pairWeight
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨hA,hB⟩
    exact ⟨ha.mp (ha'.mpr hA),hb.mp (hb'.mpr (by simpa [PairData.minorB,framePair,mul_comm] using hB))⟩
  · rintro ⟨hA,hB⟩
    exact ⟨ha'.mp (ha.mpr hA),by simpa [PairData.minorB,framePair,mul_comm] using hb'.mp (hb.mpr hB)⟩

theorem compatible_full {x y : J} (hc : Compatible2 E.Ar E.Br x y) :
    (fourCols (fun i => A i g) (fun i => A i h) (fun i => A i x) (fun i => A i y)).det ≠ 0 ∧
    (fourCols (fun i => B g i) (fun i => B h i) (fun i => B x i) (fun i => B y i)).det ≠ 0 := by
  exact ⟨(E.fourA_ne_zero _ _).mpr hc.1,(E.fourB_ne_zero _ _).mpr hc.2⟩

theorem compatible_ext {x : J} {i : Fin 4}
    (hc : extWeight2 E.Ar E.Br x (fun j => E.U j i) (fun j => E.V i j) ≠ 0) :
    (fourCols (fun k => A k g) (fun k => A k h) (fun k => A k x) (basisVec i)).det ≠ 0 ∧
    (fourCols (fun k => B g k) (fun k => B h k) (fun k => B x k) (basisVec i)).det ≠ 0 := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hc
  constructor
  · apply (E.fourA_ne_zero _ _).mpr
    rw [E.U_mulVec_basis,E.U_mulVec_basis]
    exact ha
  · apply (E.fourB_ne_zero _ _).mpr
    rw [E.V_vecMul_basis,E.V_vecMul_basis]
    exact hb

end PairEndpoint
end
end SerialFour

#print axioms SerialFour.PairEndpoint.UV_det_ne_zero
#print axioms SerialFour.PairEndpoint.complementary_tests
#print axioms SerialFour.PairEndpoint.compatible_ext
