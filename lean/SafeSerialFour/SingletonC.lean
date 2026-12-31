import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonSupport

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Exact denominator-cleared reachable representative. The actual
three-term row cancellation determines the two other coefficients. -/
theorem Chosen.C_rep_of_cancel [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i v w : Fin 4) (d : J)
    (iv : i≠v) (iw : i≠w) (jv : f i≠v) (jw : f i≠w) (vw : v≠w)
    (inactive : ∀ t,A t d*B d t=0)
    (mixed : pairTerm (B*A) (n i) d≠0) (bi : B d i≠0)
    (can : (z i-z (f i))*B d i+(z v-z (f i))*B d v=0) :
    (f (f i)=i∨f (f i)=v) ∧ HasRep A B d (Ctype z f i v w) := by
  let j := f i
  let q := f j
  have ij : i≠j := (C.fl i).symm
  have jq : j≠q := (C.fl j).symm
  have H := C.center_row_Tsupport hMin i d mixed bi
  have aj : A j d≠0 := H.dAj
  have pj : ∀ t,t≠j→A t d=0 := H.dPure
  have bj : B d j=0 := H.dBj
  have beta0 : beta z (B d) q=0 := C.beta_zero_at_supported_col hMin d inactive j aj
    (by change A j d-A q d≠0; rw [pj q jq.symm,sub_zero]; exact aj)
  have beq : B d i*(z i-z q)+B d v*(z v-z q)+B d w*(z w-z q)=0 := by
    rw [beta_order z (B d) q ij iv iw jv jw vw,bj,zero_mul] at beta0
    linear_combination beta0
  have zjv : z v-z j≠0 := sub_ne_zero.mpr (fun e=>jv (C.zd e.symm))
  have zji : z i-z j≠0 := sub_ne_zero.mpr (fun e=>ij (C.zd e))
  have qw : q≠w := by
    intro eq
    have E := beq
    rw [eq,sub_self,mul_zero,add_zero] at E
    have ca : (z i-z j)*B d i+(z v-z j)*B d v=0 := can
    have nn : B d i*(z i-z v)*(z w-z j)≠0 :=
      mul_ne_zero (mul_ne_zero bi (sub_ne_zero.mpr (fun h=>iv (C.zd h))))
        (sub_ne_zero.mpr (fun h=>jw (C.zd h.symm)))
    apply nn
    linear_combination (z v-z j)*E-(z v-z w)*ca
  have qcase : q=i∨q=v := by
    rcases four_exhaust (r:=i) (s:=j) (i:=v) (j:=w) ij iv.symm jv.symm iw.symm jw.symm vw q with eq|eq|eq|eq
    · exact Or.inl eq
    · exact False.elim (jq eq.symm)
    · exact Or.inr eq
    · exact False.elim (qw eq)
  have zwq : z w-z q≠0 := sub_ne_zero.mpr (fun e=>qw (C.zd e.symm))
  let scale := B d i/((z v-z j)*(z w-z q))
  have sc : scale≠0 := div_ne_zero bi (mul_ne_zero zjv zwq)
  have ebi : B d i=scale*((z v-z j)*(z w-z q)) := by
    exact (div_mul_cancel₀ _ (mul_ne_zero zjv zwq)).symm
  have ca : (z i-z j)*B d i+(z v-z j)*B d v=0 := can
  rw [ebi] at ca
  have ebv : B d v= -scale*((z i-z j)*(z w-z q)) := by
    apply mul_right_cancel₀ zjv
    linear_combination ca
  rw [ebi,ebv] at beq
  have ebw : B d w= -scale*((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q)) := by
    apply mul_right_cancel₀ zwq
    linear_combination beq
  refine ⟨qcase,⟨A j d,scale,aj,sc,?_,?_⟩⟩
  · intro t
    exact pure_vec (fun r=>A r d) j pj t
  · intro t
    rcases four_exhaust (r:=i) (s:=j) (i:=v) (j:=w) ij iv.symm jv.symm iw.symm jw.symm vw t with eq|eq|eq|eq
    · subst t
      change B d i=scale*((z v-z j)*(z w-z q)*e i i -
        (z i-z j)*(z w-z q)*e v i -
        ((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q))*e w i)
      simpa [e,iv,iw] using ebi
    · subst t
      change B d j=scale*((z v-z j)*(z w-z q)*e i j -
        (z i-z j)*(z w-z q)*e v j -
        ((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q))*e w j)
      have jv' : j≠v := jv
      have jw' : j≠w := jw
      simp [e,ij,ij.symm,jv',jw',bj]
    · subst t
      change B d v=scale*((z v-z j)*(z w-z q)*e i v -
        (z i-z j)*(z w-z q)*e v v -
        ((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q))*e w v)
      rw [ebv]
      simp [e,iv.symm,vw]
      try ring
    · subst t
      change B d w=scale*((z v-z j)*(z w-z q)*e i w -
        (z i-z j)*(z w-z q)*e v w -
        ((z v-z j)*(z i-z q)-(z i-z j)*(z v-z q))*e w w)
      rw [ebw]
      simp [e,iw.symm,vw.symm]
      try ring

theorem Chosen.reachable_type [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0)
    (bi : B d i≠0) :
    ((f (f i)=i∨f (f i)=k) ∧ HasRep A B d (Ctype z f i k l)) ∨
    ((f (f i)=i∨f (f i)=l) ∧ HasRep A B d (Ctype z f i l k)) := by
  obtain ⟨v,vi,can⟩ := center_column_cancellation A B hMin (C.active_at i) mixed bi
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  have af (r : Fin 4) : A r (n i)=a*(z r-z (f i)) := ae r
  have can' : (z i-z (f i))*B d i+(z v-z (f i))*B d v=0 := by
    rw [af i,af v] at can
    by_contra nz
    apply mul_ne_zero an nz
    linear_combination can
  have vj : v≠f i := by
    intro eq
    rw [eq,sub_self,zero_mul,add_zero] at can'
    exact mul_ne_zero (sub_ne_zero.mpr (fun e=>(C.fl i) (C.zd e).symm)) bi can'
  rcases four_exhaust (r:=i) (s:=f i) (i:=k) (j:=l) (C.fl i).symm ik.symm jk.symm il.symm jl.symm kl v with e|e|e|e
  · exact False.elim (vi e)
  · exact False.elim (vj e)
  · exact Or.inl (C.C_rep_of_cancel hMin i k l d ik il jk jl kl inactive mixed bi (e ▸ can'))
  · exact Or.inr (C.C_rep_of_cancel hMin i l k d il ik jl jk kl.symm inactive mixed bi (e ▸ can'))

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.reachable_type
