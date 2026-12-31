import SerialFour.CharThreeRankOnePure
import SerialFour.CharThreeTriFinal

open Matrix
open scoped Matrix BigOperators
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def triInv (lam : K) : Matrix (Fin 3) (Fin 3) K := !![1,-1,1-lam;0,1,-1;0,0,1]

theorem triInv_mul (lam : K) : triInv lam*triMat lam=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triInv,triMat,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> ring

namespace RankOneFrame
variable {X : Matrix (Fin 3) J K} {Y : Matrix J (Fin 3) K} {α β : Fin 3→K}
variable (H : RankOneFrame X Y α β)
include H

/-- The other possible multiply-active perturbation: α is supported
on s,r, β on r,t, with all four indicated entries nonzero.
Relabel, scale the middle row, and conjugate to the literal
unitriangular matrix. -/
theorem serial_of_opposite_extra (s r t : Fin 3)
    (hsr : s≠r) (hst : s≠t) (hrt : r≠t)
    (has : α s≠0) (har : α r≠0) (hat : α t=0)
    (hbs : β s=0) (hbr : β r≠0) (hbt : β t≠0) : SerialFlag X Y := by
  let f := emb3 s r t hsr hst hrt
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective f
    ⟨f.injective,Finite.injective_iff_surjective.mp f.injective⟩
  have he0 : e 0=s := rfl
  have he1 : e 1=r := rfl
  have he2 : e 2=t := rfl
  let δ := 1+α r*β r
  let a := α s*β r
  let b := α s*β t
  let c0 := α r*β t
  have ha : a≠0 := mul_ne_zero has hbr
  have hb : b≠0 := mul_ne_zero has hbt
  have hc0 : c0≠0 := mul_ne_zero har hbt
  have hM : (X*Y).submatrix e e = !![1,a,b;0,δ,c0;0,0,1] := by
    ext i j
    change (X*Y) (e i) (e j)=_
    rw [H.prod]
    fin_cases i <;> fin_cases j <;>
      simp [he0,he1,he2,hsr,hst,hrt,Ne.symm hsr,Ne.symm hst,Ne.symm hrt,hat,hbs,a,b,c0,δ]
  have hδ : δ≠0 := by
    have hd : ((X*Y).submatrix e e).det≠0 := by
      rw [Matrix.det_submatrix_equiv_self]
      exact H.det_ne
    rw [hM,Matrix.det_fin_three] at hd
    simpa using hd
  let c := c0/δ
  have hc : c≠0 := div_ne_zero hc0 hδ
  have hac : a*c≠0 := mul_ne_zero ha hc
  let lam := b/(a*c)
  have hlam : lam≠0 := div_ne_zero hb hac
  have hlam1 : lam≠1 := by
    intro h
    have hbr' : b=a*c := by
      change b/(a*c)=1 at h
      simpa using (div_eq_iff hac).mp h
    have hcMul : c*δ=c0 := by dsimp [c]; field_simp [hδ]
    have hcalc : b*δ-a*c0=b := by dsimp [b,δ,a,c0]; ring
    have hz : b*δ-a*c0=0 := by rw [hbr',mul_assoc,hcMul,sub_self]
    exact hb (hcalc.symm.trans hz)
  let p : Fin 3→K := ![1,a/δ,a*c]
  let q : Fin 3→K := ![1,a⁻¹,(a*c)⁻¹]
  have hp : ∀i,p i≠0 := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact div_ne_zero ha hδ
    · exact hac
  have hq : ∀i,q i≠0 := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact inv_ne_zero ha
    · exact inv_ne_zero hac
  let X' := chart3A X e p
  let Y' := chart3B Y e q
  have hProd : X'*Y'=triMat lam := by
    ext i j
    change (chart3A X e p*chart3B Y e q) i j=_
    rw [chart3_prod_entry]
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M i j) hM
    change (X*Y) (e i) (e j)=_ at heq
    rw [heq]
    fin_cases i <;> fin_cases j <;>
      simp [p,q,triMat,lam,c] <;> field_simp [ha,hδ,hc0] <;> ring
  have hV : Viable3 X' Y' := viable3_chart X Y e p q hp hq H.viable
  have hInv : triInv lam=(X'*Y')⁻¹ := inv_unique_left (by rw [hProd]; exact triInv_mul lam)
  have hT : ∀ d, Y' d 0*(X' 0 d-X' 1 d+(1-lam)*X' 2 d)+
      Y' d 1*(X' 1 d-X' 2 d)+Y' d 2*X' 2 d=0 := by
    -- actual normalized trace of transformed factors
    intro d
    have hh : donorTrace ((X'*Y')⁻¹*X') Y' d=0 := trace_chart X Y H.det_ne H.trace e p q hp hq d
    rw [←hInv,donorTrace,Fin.sum_univ_three] at hh
    simp [Matrix.mul_apply,Fin.sum_univ_three,triInv] at hh
    linear_combination hh
  have hSer := serial3_tracefree_triangular X' Y' lam hlam hlam1 hProd hT hV
  exact chart3_flag_lifts X Y e p q (serialFlag3_of_serial3 X' Y' hSer)

end RankOneFrame
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.RankOneFrame.serial_of_opposite_extra
