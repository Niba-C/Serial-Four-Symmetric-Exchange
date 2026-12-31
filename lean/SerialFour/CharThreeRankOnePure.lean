import SerialFour.CharThreeChart3
import SerialFour.CharThreeShearFinal

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

/-- Literal rank-one perturbation of the identity with normalized
trace-free actual donor factors. -/
structure RankOneFrame (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (α β : Fin 3→K) : Prop where
  prod : ∀ i j, (X*Y) i j=(if i=j then 1 else 0)+α i*β j
  det_ne : (X*Y).det≠0
  trace : ∀ d, donorTrace ((X*Y)⁻¹*X) Y d=0
  viable : Viable3 X Y

namespace RankOneFrame
variable {X : Matrix (Fin 3) J K} {Y : Matrix J (Fin 3) K} {α β : Fin 3→K}
variable (H : RankOneFrame X Y α β)
include H

/-- One of the two rank-one factors has at most one supported
coordinate. Normalize the exceptional diagonal and use pure shear. -/
theorem serial_of_pure_column (j : Fin 3) (hβ : ∀ k≠j,β k=0)
    (h2 : (2:K)≠0) : SerialFlag X Y := by
  let δ := 1+α j*β j
  have hδ : δ≠0 := by
    intro hz
    apply H.det_ne
    apply Matrix.det_eq_zero_of_row_eq_zero (i:=j)
    intro k
    rw [H.prod]
    by_cases hk : k=j
    · subst k
      simpa [δ] using hz
    · simp [Ne.symm hk,hβ k hk]
  have hδ0 : 1+α j*β j≠0 := hδ
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  have he0 : e 0=j := by simp [e]
  have he1 : e 1≠j := by
    intro h
    exact (by decide : (1:Fin 3)≠0) (e.injective (h.trans he0.symm))
  have he2 : e 2≠j := by
    intro h
    exact (by decide : (2:Fin 3)≠0) (e.injective (h.trans he0.symm))
  let p : Fin 3→K := fun i => if i=0 then δ⁻¹ else 1
  let q : Fin 3→K := fun _=>1
  have hp : ∀ i,p i≠0 := by
    intro i
    by_cases hi : i=0 <;> simp [p,hi,inv_ne_zero hδ]
  have hq : ∀ i,q i≠0 := by intro i; exact one_ne_zero
  let X' := chart3A X e p
  let Y' := chart3B Y e q
  let u := α (e 1)*β j
  let v := α (e 2)*β j
  have hProd : X'*Y'=shear (1 : Matrix (Fin 3) (Fin 3) K) u v := by
    ext i k
    change (chart3A X e p*chart3B Y e q) i k=_
    rw [chart3_prod_entry,H.prod]
    have heq : e i=e k ↔ i=k := e.injective.eq_iff
    simp only [heq]
    fin_cases i <;> fin_cases k <;>
      simp [p,q,he0,hβ _ he1,hβ _ he2,u,v,δ,Matrix.one_apply,shear] <;>
      field_simp [hδ0] <;> ring
  have hViable : Viable3 X' Y' := viable3_chart X Y e p q hp hq H.viable
  have hTr := trace_chart X Y H.det_ne H.trace e p q hp hq
  let N := shear (1 : Matrix (Fin 3) (Fin 3) K) (-u) (-v)
  have hN : N*(X'*Y')=1 := by
    unfold N
    rw [shear_mul,Matrix.one_mul,hProd]
    simpa only [neg_neg] using (shear_cancel (1 : Matrix (Fin 3) (Fin 3) K) (-u) (-v))
  have hInv : N=(X'*Y')⁻¹ := inv_unique_left hN
  have hNT : ∀ d, donorTrace (shear X' (-u) (-v)) Y' d=0 := by
    intro d
    have hh : donorTrace ((X'*Y')⁻¹*X') Y' d=0 := hTr d
    rw [←hInv] at hh
    have hNX : N*X' = shear X' (-u) (-v) := by
      ext i d
      unfold N
      fin_cases i <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> ring
    rw [hNX] at hh
    exact hh
  have hSer := serial3_tracefree_shear X' Y' u v hProd hNT hViable h2
  exact chart3_flag_lifts X Y e p q (serialFlag3_of_serial3 X' Y' hSer)

theorem transpose : RankOneFrame Y.transpose X.transpose β α := by
  have h := trace_transpose X Y H.det_ne H.trace
  constructor
  · intro i j
    rw [←Matrix.transpose_mul]
    change (X*Y) j i=_
    rw [H.prod]
    simp [eq_comm,mul_comm]
  · exact h.1
  · exact h.2
  · exact viable3_transpose X Y H.viable

theorem serial_of_pure_row (j : Fin 3) (hα : ∀ k≠j,α k=0)
    (h2 : (2:K)≠0) : SerialFlag X Y :=
  serialFlag_transpose_lift X Y (H.transpose.serial_of_pure_column j hα h2)

end RankOneFrame
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.RankOneFrame.serial_of_pure_column
