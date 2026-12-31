import SerialFour.Pivot
import SerialFour.TraceFreePairViable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Determinant of the genuine rank-three pivot aggregate. The
rank-one update identity is expanded at three fixed coordinates. -/
theorem traced_pivot_det
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0) :
    (pivotA A i g*pivotB B i g).det=(B*A) g g/(A i g*B g i) := by
  have hd : (pivotA A i g*pivotB B i g).det =
      1+∑ j : Fin 3,(A (i.succAbove j) g/A i g)*(B g (i.succAbove j)/B g i) := by
    rw [Matrix.det_fin_three]
    simp [pivot_product_apply A B hAB,Fin.sum_univ_three] <;> ring
  rw [hd,Matrix.mul_apply,Fin.sum_univ_succAbove _ i]
  simp only [Fin.sum_univ_three]
  field_simp [ha,hb]
  <;> ring

/-- Residual normalized Gram matrix is the exact Schur complement at the
traced donor, despite a possibly nonidentity residual aggregate. -/
theorem traced_pivot_gram_schur
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (ht : (B*A) g g≠0) :
    let X := pivotA A i g
    let Y := pivotB B i g
    ∀ d e,(Y*((X*Y)⁻¹*X)) d e=(B*A) d e-
      (B*A) d g*(B*A) g e/(B*A) g g := by
  let X := pivotA A i g
  let Y := pivotB B i g
  let L := pivotLeft A i g
  let R := pivotRight B i g
  let M := X*Y
  let P := R*M⁻¹*L
  let D : Matrix (Fin 4) (Fin 4) K := 1-P
  let U : Matrix (Fin 4) Unit K := fun r _=>A r g/(B*A) g g
  let V : Matrix Unit (Fin 4) K := fun _ s=>B g s
  have hX : X=L*A := pivotA_eq_left A i g
  have hY : Y=B*R := pivotB_eq_right B i g
  have hLR : L*R=M := by
    change L*R=X*Y
    calc
      L*R = (L*(A*B))*R := by rw [hAB,Matrix.mul_one]
      _ = X*Y := by rw [hX,hY]; simp only [Matrix.mul_assoc]
  have hdet : M.det≠0 := by
    change (pivotA A i g*pivotB B i g).det≠0
    rw [traced_pivot_det A B hAB i g ha hb]
    exact div_ne_zero ht (mul_ne_zero ha hb)
  have hLP : L*P=L := by
    calc
      _ = (L*R)*M⁻¹*L := by unfold P; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLR,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mul]
  have hLD : L*D=0 := by rw [show D=1-P from rfl,Matrix.mul_sub,Matrix.mul_one,hLP,sub_self]
  have hVR : V*R=0 := by
    ext u j
    change (V*pivotRight B i g) u j=0
    rw [mul_pivotRight_apply]
    change B g (i.succAbove j)-B g i*(B g (i.succAbove j)/B g i)=0
    field_simp [hb]
    <;> ring
  have hVD : V*D=V := by
    have hVP : V*P=0 := by
      calc
        _ = (V*R)*M⁻¹*L := by unfold P; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVR,Matrix.zero_mul,Matrix.zero_mul]
    rw [show D=1-P from rfl,Matrix.mul_sub,Matrix.mul_one,hVP,sub_zero]
  have hDL (r s : Fin 4) : D r s=(A r g/A i g)*D i s := by
    by_cases hr : r=i
    · subst r;rw [div_self ha,one_mul]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hr
      have hh := congrArg (fun W : Matrix (Fin 3) (Fin 4) K=>W j s) hLD
      change (pivotLeft A i g*D) j s=0 at hh
      rw [pivotLeft_mul_apply] at hh
      exact sub_eq_zero.mp hh
  have hV (s : Fin 4) : B g s=((B*A) g g/A i g)*D i s := by
    have hh := congrArg (fun W : Matrix Unit (Fin 4) K=>W () s) hVD
    change (∑ r : Fin 4,B g r*D r s)=B g s at hh
    calc
      B g s = ∑ r : Fin 4,B g r*D r s := hh.symm
      _ = ∑ r : Fin 4,(B g r*A r g/A i g)*D i s := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hDL]
        ring
      _ = ((∑ r : Fin 4,B g r*A r g)/A i g)*D i s := by
        simp only [div_eq_mul_inv,←Finset.sum_mul]
      _ = _ := rfl
  have hD (r s : Fin 4) : D r s=A r g*B g s/(B*A) g g := by
    have he : D i s=A i g*B g s/(B*A) g g := by
      apply (eq_div_iff ht).mpr
      have hh := hV s
      field_simp [ha] at hh
      linear_combination -hh
    rw [hDL,he]
    field_simp [ha,ht]
    <;> ring
  have hDU : D=U*V := by
    ext r s
    rw [hD]
    change A r g*B g s/(B*A) g g=∑ z : Unit,U r z*V z s
    rw [Fintype.sum_unique]
    change A r g*B g s/(B*A) g g=(A r g/(B*A) g g)*B g s
    ring
  have hP : P=1-U*V := by
    rw [←hDU,show D=1-P from rfl,sub_sub_cancel]
  have hG : Y*(M⁻¹*X)=B*P*A := by
    rw [hX,hY]
    unfold P
    simp only [Matrix.mul_assoc]
  have hG' : Y*(M⁻¹*X)=B*A-(B*U)*(V*A) := by
    rw [hG,hP,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have hBU (d : J) : (B*U) d ()=(B*A) d g/(B*A) g g := by
    change (∑ r : Fin 4,B d r*(A r g/(B*A) g g))=
      (∑ r : Fin 4,B d r*A r g)/(B*A) g g
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hVA (d : J) : (V*A) () d=(B*A) g d := rfl
  change ∀ d e,(Y*(M⁻¹*X)) d e=(B*A) d e-
    (B*A) d g*(B*A) g e/(B*A) g g
  intro d e
  have hUV : ((B*U)*(V*A)) d e=(B*A) d g*(B*A) g e/(B*A) g g := by
    change (∑ z : Unit,(B*U) d z*(V*A) z e)=_
    rw [Fintype.sum_unique,hBU,hVA]
    ring
  rw [hG',Matrix.sub_apply,hUV]

/-- Every normalized residual donor trace equals the corresponding
actual principal pair term divided by the nonzero pivot trace. -/
theorem traced_pivot_donorTrace_zero
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (ht : (B*A) g g≠0) (hT : ∀d,pairTerm (B*A) g d=0) :
    let X := pivotA A i g
    let Y := pivotB B i g
    ∀ d,donorTrace ((X*Y)⁻¹*X) Y d=0 := by
  let X := pivotA A i g
  let Y := pivotB B i g
  let M := X*Y
  change ∀ d,donorTrace (M⁻¹*X) Y d=0
  intro d
  have he : donorTrace (M⁻¹*X) Y d=(Y*(M⁻¹*X)) d d := by
    change (∑ j : Fin 3,(M⁻¹*X) j d*Y d j)=
      ∑ j : Fin 3,Y d j*(M⁻¹*X) j d
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  have hS := traced_pivot_gram_schur A B hAB i g ha hb ht d d
  change (Y*(M⁻¹*X)) d d=_ at hS
  rw [hS]
  apply (sub_eq_zero.mpr _)
  apply (eq_div_iff ht).mpr
  have hh := hT d
  unfold pairTerm at hh
  linear_combination hh

end
end SerialFour.CharThree
#print axioms SerialFour.CharThree.traced_pivot_det
#print axioms SerialFour.CharThree.traced_pivot_gram_schur
#print axioms SerialFour.CharThree.traced_pivot_donorTrace_zero
