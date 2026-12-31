import SerialFour.CharThreeTracedMain
import SerialFour.DenseO2Finish
import SerialFour.CharThreeScalar
import SerialFour.LocalReciprocal

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem minimum_no_dense_any [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (d : J) : (∃ i,A i d=0)∧(∃ i,B d i=0) := by
  by_cases ht : (B*A) d d=0
  · by_cases ha : ∃ i,A i d*B d i≠0
    · exact minimum_O_no_dense A B hMin d ht ha
    · push_neg at ha
      obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).2 d
      obtain ⟨j,hj⟩ := (minimum_bilateral A B hMin).1 d
      exact ⟨⟨i,(mul_eq_zero.mp (ha i)).resolve_right hi⟩,
        ⟨j,(mul_eq_zero.mp (ha j)).resolve_left hj⟩⟩
  · obtain ⟨r,hr,hcenter⟩ := minimum_nonzero_trace_singleton_charThree A B hMin d ht
    obtain ⟨⟨i,hir,hai⟩,⟨j,hjr,hbj⟩⟩ :=
      minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hr).1 (mul_ne_zero_iff.mp hr).2
    refine ⟨⟨j,?_⟩,⟨i,?_⟩⟩
    · by_contra hn
      exact hjr (hcenter j (mul_ne_zero hn hbj))
    · by_contra hn
      exact hir (hcenter i (mul_ne_zero hai hn))

/-- Full endpoint chart with one monomial local factor. The first three
label and target positions index the retained local triple. -/
structure MonoEndpoint (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) where
  f : Fin 4↪J
  e : Equiv.Perm (Fin 4)
  fullA : (A.submatrix id f).det≠0
  fullB : (B.submatrix f id).det≠0
  active : ∀ i : Fin 3,A (e i.castSucc) (f i.castSucc)*B (f i.castSucc) (e i.castSucc)≠0
  mono : ∀ i j : Fin 3,i≠j→A (e i.castSucc) (f j.castSucc)=0
  recip : ∀ i j : Fin 3,i≠j→
    B (f i.castSucc) (e j.castSucc)*B (f j.castSucc) (e i.castSucc)=
      B (f i.castSucc) (e i.castSucc)*B (f j.castSucc) (e j.castSucc)
  localB : (B.submatrix (fun i : Fin 3=>f i.castSucc) (fun i : Fin 3=>e i.castSucc)).det≠0

namespace MonoEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (E : MonoEndpoint A B)

def row (i : Fin 3) : Fin 4 := E.e i.castSucc
def label (i : Fin 3) : J := E.f i.castSucc
def lastRow : Fin 4 := E.e 3
def lastLabel : J := E.f 3

theorem row_ne {i j : Fin 3} (h : i≠j) : E.row i≠E.row j := fun he=>
  h (Fin.castSucc_injective 3 (E.e.injective he))

theorem row_ne_last (i : Fin 3) : E.row i≠E.lastRow := by
  intro he
  have he' := E.e.injective he
  fin_cases i <;> contradiction

theorem label_ne {i j : Fin 3} (h : i≠j) : E.label i≠E.label j := fun he=>
  h (Fin.castSucc_injective 3 (E.f.injective he))

theorem label_ne_last (i : Fin 3) : E.label i≠E.lastLabel := by
  intro he
  have he' := E.f.injective he
  fin_cases i <;> contradiction

theorem row_cases (u : Fin 4) : (∃ i : Fin 3,u=E.row i)∨u=E.lastRow := by
  have he : u=E.e (E.e.symm u) := (E.e.apply_symm_apply u).symm
  generalize hx : E.e.symm u=x at he
  fin_cases x
  · exact Or.inl ⟨0,he⟩
  · exact Or.inl ⟨1,he⟩
  · exact Or.inl ⟨2,he⟩
  · exact Or.inr he

theorem localA_ne (i : Fin 3) : A (E.row i) (E.label i)≠0 :=
  (mul_ne_zero_iff.mp (E.active i)).1

theorem localB_ne (i j : Fin 3) : B (E.label i) (E.row j)≠0 :=
  reciprocal_entry_nonzero _ (fun i=>(mul_ne_zero_iff.mp (E.active i)).2) E.recip i j

theorem extraA_ne [CharP K 3] (hMin : MinimumFailure A B) (i : Fin 3) :
    A E.lastRow (E.label i)≠0 := by
  obtain ⟨⟨u,hui,hu⟩,_⟩ := minimum_no_pure_active A B hMin (E.localA_ne i) (E.localB_ne i i)
  rcases E.row_cases u with ⟨j,hj⟩|hj
  · have hne : j≠i := fun hz=>hui (hj.trans (congrArg E.row hz))
    exact False.elim (hu (hj.symm ▸ E.mono j i hne))
  · exact hj ▸ hu

theorem extraB_zero [CharP K 3] (hMin : MinimumFailure A B) (i : Fin 3) :
    B (E.label i) E.lastRow=0 := by
  obtain ⟨u,hu⟩ := (minimum_no_dense_any A B hMin (E.label i)).2
  rcases E.row_cases u with ⟨j,hj⟩|hj
  · exact False.elim (E.localB_ne i j (hj ▸ hu))
  · exact hj ▸ hu

theorem lastB_ne [CharP K 3] (hMin : MinimumFailure A B) :
    B E.lastLabel E.lastRow≠0 := by
  by_contra hn
  apply E.fullB
  apply Matrix.det_eq_zero_of_column_eq_zero E.lastRow
  intro i
  fin_cases i
  · exact E.extraB_zero hMin 0
  · exact E.extraB_zero hMin 1
  · exact E.extraB_zero hMin 2
  · exact hn

theorem nonprincipalB [CharP K 3] {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    B (E.label i) (E.row i)*B (E.label k) (E.row j)-
      B (E.label i) (E.row j)*B (E.label k) (E.row i)≠0 :=
  reciprocal_nonprincipal _ E.localB (fun i=>E.localB_ne i i) E.recip hij hik hjk

theorem full_order [CharP K 3] {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    PairedFull A B (E.label i) E.lastLabel (E.label k) (E.label j) := by
  let I := i.castSucc
  let J' := j.castSucc
  let K' := k.castSucc
  have hI : I≠3 := by fin_cases i <;> decide
  have hJ : J'≠3 := by fin_cases j <;> decide
  have hK : K'≠3 := by fin_cases k <;> decide
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four I 3 K' J' hI
    (fun he=>hik (Fin.castSucc_injective 3 he)) (fun he=>hij (Fin.castSucc_injective 3 he))
    (Ne.symm hK) (Ne.symm hJ) (fun he=>hjk (Fin.castSucc_injective 3 he.symm))
  have ha : (A.submatrix id E.f).submatrix id e=A.submatrix id ![E.label i,E.lastLabel,E.label k,E.label j] := by
    ext a b
    fin_cases b <;> simp [Matrix.submatrix_apply,e0,e1,e2,e3,I,J',K',label,lastLabel]
  have hb : (B.submatrix E.f id).submatrix e id=B.submatrix ![E.label i,E.lastLabel,E.label k,E.label j] id := by
    ext a b
    fin_cases a <;> simp [Matrix.submatrix_apply,e0,e1,e2,e3,I,J',K',label,lastLabel]
  exact ⟨ha ▸ (col_perm_det_ne_zero _ e).mpr E.fullA,hb ▸ (row_perm_det_ne_zero _ e).mpr E.fullB⟩

theorem full_order_last_second [CharP K 3] {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    PairedFull A B (E.label i) E.lastLabel (E.label k) (E.label j) := E.full_order hij hik hjk

/-- The first generic serial chain when an extending column has an
additional nonzero local entry. -/
theorem extension_first_constraint [CharP K 3] (hMin : MinimumFailure A B)
    {i j : Fin 3} (hij : i≠j) (hj : A (E.row j) E.lastLabel≠0) :
    A (E.row i) (E.label i)*A E.lastRow E.lastLabel =
      A (E.row i) E.lastLabel*A E.lastRow (E.label i) := by
  by_contra hn
  obtain ⟨k,hik,hjk⟩ := exists_third3 i j hij
  have ha := E.localA_ne i
  have hb := E.localB_ne i i
  have hd := E.lastB_ne hMin
  have hR : (framePair A B (E.label i) E.lastLabel).Reach (E.row i) E.lastRow := by
    refine ⟨?_,Or.inl (Or.inl (mul_ne_zero ha hb))⟩
    change (A (E.row i) (E.label i)*A E.lastRow E.lastLabel-
      A (E.row i) E.lastLabel*A E.lastRow (E.label i))*
      (B (E.label i) (E.row i)*B E.lastLabel E.lastRow-
      B (E.label i) E.lastRow*B E.lastLabel (E.row i))≠0
    rw [E.extraB_zero hMin i,zero_mul,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (mul_ne_zero hb hd)
  have hA3 : (A.submatrix ![E.row i,E.lastRow,E.row j]
      ![E.label i,E.lastLabel,E.label k]).det≠0 := by
    have he : (A.submatrix ![E.row i,E.lastRow,E.row j]
        ![E.label i,E.lastLabel,E.label k]).det =
        -A (E.row i) (E.label i)*A E.lastRow (E.label k)*A (E.row j) E.lastLabel := by
      rw [Matrix.det_fin_three]
      have hi0 : A (E.row i) (E.label k)=0 := E.mono i k hik
      have hj0 : A (E.row j) (E.label i)=0 := E.mono j i (Ne.symm hij)
      have hj1 : A (E.row j) (E.label k)=0 := E.mono j k hjk
      simp [Matrix.submatrix_apply,hi0,hj0,hj1]
    rw [he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (E.extraA_ne hMin k)) hj
  have hB3 : (B.submatrix ![E.label i,E.lastLabel,E.label k]
      ![E.row i,E.lastRow,E.row j]).det≠0 := by
    have he : (B.submatrix ![E.label i,E.lastLabel,E.label k]
        ![E.row i,E.lastRow,E.row j]).det =
        B E.lastLabel E.lastRow*(B (E.label i) (E.row i)*B (E.label k) (E.row j)-
          B (E.label i) (E.row j)*B (E.label k) (E.row i)) := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,E.extraB_zero hMin i,E.extraB_zero hMin k]
      ring
    rw [he]
    exact mul_ne_zero hd (E.nonprincipalB hij hik hjk)
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 (E.row_ne_last i)
    (E.row_ne hij) (E.row_ne hik) (Ne.symm (E.row_ne_last j)) (Ne.symm (E.row_ne_last k))
    (E.row_ne hjk) hR ⟨hA3,hB3⟩ (E.full_order hij hik hjk))

end MonoEndpoint
end
end SerialFour

#print axioms SerialFour.MonoEndpoint.extension_first_constraint
