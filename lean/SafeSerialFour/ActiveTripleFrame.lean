import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleRetainFinish

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure ActiveTripleEndpoint (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) where
  f : Fin 4↪J
  u : Fin 4
  fullA : (A.submatrix id f).det≠0
  fullB : (B.submatrix f id).det≠0
  localA : (omitA3 A f u 3).det≠0
  localB : (omitB3 B f u 3).det≠0
  active : ∀ d : Fin 3, IsActive A B (f d.castSucc)

namespace ActiveTripleEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (E : ActiveTripleEndpoint A B)

def row (i : Fin 3) : Fin 4 := E.u.succAbove i
def label (d : Fin 3) : J := E.f d.castSucc
def lastLabel : J := E.f 3
def Retains (d : Fin 3) : Prop := ∃ i : Fin 3,A (E.row i) (E.label d)*B (E.label d) (E.row i)≠0
def UniqueLocal (d i : Fin 3) : Prop :=
  A (E.row i) (E.label d)*B (E.label d) (E.row i)≠0 ∧
    ∀ j≠i,A (E.row j) (E.label d)*B (E.label d) (E.row j)=0

theorem row_ne {i j : Fin 3} (h : i≠j) : E.row i≠E.row j :=
  fun he=>h (Fin.succAbove_right_injective he)

theorem row_ne_last (i : Fin 3) : E.row i≠E.u := Fin.succAbove_ne _ _

theorem notRetains_zero {d : Fin 3} (hd : ¬E.Retains d) (i : Fin 3) :
    A (E.row i) (E.label d)*B (E.label d) (E.row i)=0 :=
  by_contra (fun hn=>hd ⟨i,hn⟩)

theorem notRetains_active {d : Fin 3} (hd : ¬E.Retains d) :
    A E.u (E.label d)*B (E.label d) E.u≠0 := by
  obtain ⟨i,ha,hb⟩ := E.active d
  by_cases he : i=E.u
  · exact he ▸ mul_ne_zero ha hb
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq he
    exact False.elim (mul_ne_zero ha hb (hj ▸ E.notRetains_zero hd j))

theorem notRetains_trace {d : Fin 3} (hd : ¬E.Retains d) :
    (B*A) (E.label d) (E.label d)≠0 := by
  have h := E.notRetains_active hd
  rw [Matrix.mul_apply,Finset.sum_eq_single E.u]
  · rw [mul_comm]; exact h
  · intro i _ hi
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
    rw [mul_comm]; exact hj ▸ E.notRetains_zero hd j
  · simp

theorem ordered [SafeCharFour K] {i j k g h d : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hgh : g≠h) (hgd : g≠d) (hhd : h≠d) :
    PairedTriple A B (E.row i) (E.row j) (E.row k) (E.label g) (E.label h) (E.label d) ∧
    PairedFull A B (E.label g) (E.label h) (E.label d) E.lastLabel := by
  have hcast (x : Fin 3) : (3 : Fin 4).succAbove x=x.castSucc := by fin_cases x <;> rfl
  have ha := det_reorder3_ne _ E.localA hij hik hjk hgh hgd hhd
  have hb := det_reorder3_ne _ E.localB hgh hgd hhd hij hik hjk
  have heA : (omitA3 A E.f E.u 3).submatrix ![i,j,k] ![g,h,d] =
      A.submatrix ![E.row i,E.row j,E.row k] ![E.label g,E.label h,E.label d] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply,row,label,omitA3,hcast]
  have heB : (omitB3 B E.f E.u 3).submatrix ![g,h,d] ![i,j,k] =
      B.submatrix ![E.label g,E.label h,E.label d] ![E.row i,E.row j,E.row k] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.submatrix_apply,row,label,omitB3,hcast]
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four g.castSucc h.castSucc d.castSucc 3
    (fun he=>hgh (Fin.castSucc_injective 3 he))
    (fun he=>hgd (Fin.castSucc_injective 3 he)) (by fin_cases g <;> decide)
    (fun he=>hhd (Fin.castSucc_injective 3 he)) (by fin_cases h <;> decide) (by fin_cases d <;> decide)
  have ha4 : (A.submatrix id E.f).submatrix id e=
      A.submatrix id ![E.label g,E.label h,E.label d,E.lastLabel] := by
    ext a b
    fin_cases b <;> simp [Matrix.submatrix_apply,e0,e1,e2,e3,label,lastLabel]
  have hb4 : (B.submatrix E.f id).submatrix e id=
      B.submatrix ![E.label g,E.label h,E.label d,E.lastLabel] id := by
    ext a b
    fin_cases a <;> simp [Matrix.submatrix_apply,e0,e1,e2,e3,label,lastLabel]
  exact ⟨⟨heA ▸ ha,heB ▸ hb⟩,⟨ha4 ▸ (col_perm_det_ne_zero _ e).mpr E.fullA,
    hb4 ▸ (row_perm_det_ne_zero _ e).mpr E.fullB⟩⟩

theorem tripleTerm_order {g h d : Fin 3} (hgh : g≠h) (hgd : g≠d) (hhd : h≠d) :
    tripleTerm (B*A) (E.label g) (E.label h) (E.label d)=
      tripleTerm (B*A) (E.label 0) (E.label 1) (E.label 2) := by
  obtain ⟨e,e0,e1,e2⟩ := exists_perm_three g h d hgh hgd hhd
  let M := (B*A).submatrix E.label E.label
  have he : M.submatrix e e=(B*A).submatrix ![E.label g,E.label h,E.label d]
      ![E.label g,E.label h,E.label d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.submatrix_apply,e0,e1,e2]
  have he' : M=(B*A).submatrix ![E.label 0,E.label 1,E.label 2] ![E.label 0,E.label 1,E.label 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←tripleTerm_det,←tripleTerm_det,←he,←he']
  exact Matrix.det_submatrix_equiv_self e M

theorem all_retains_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    (hAct : ∀ d,E.Retains d) : False :=
  minimum_all_retain_impossible A B hMin E.f E.fullA E.fullB E.u E.localA E.localB hAct

end ActiveTripleEndpoint
end
end SafeSerialFour

#print axioms SafeSerialFour.ActiveTripleEndpoint.ordered
#print axioms SafeSerialFour.ActiveTripleEndpoint.tripleTerm_order
