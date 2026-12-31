import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonSupport
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Necessary pure-column, non-center-row partner types. Both elementary
single-row directions and the two-row cancellation direction are exact. -/
theorem Chosen.pure_column_type [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0)
    (bi : B d i=0) (ak : A k d=0) (al : A l d=0) :
    (f (f i)=k ∧ f k≠f i ∧ HasRep A B d (A1 f i k)) ∨
    (f (f i)=l ∧ f l≠f i ∧ HasRep A B d (A1 f i l)) ∨
    (f (f i)=i ∧ f k≠f i ∧ f l≠f i ∧ HasRep A B d (A2 z f i k l)) := by
  let j := f i
  let q := f j
  have ij : i≠j := (C.fl i).symm
  have jq : j≠q := (C.fl j).symm
  obtain ⟨ai,aj,bj,bt⟩ := C.partner_basic hMin i d inactive mixed
  have pureA (t : Fin 4) (tj : t≠j) : A t d=0 := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl t with eq|eq|eq|eq
    · exact eq.symm ▸ ai
    · exact False.elim (tj eq)
    · exact eq.symm ▸ ak
    · exact eq.symm ▸ al
  have beta0 : beta z (B d) q=0 := C.beta_zero_at_supported_col hMin d inactive j aj
    (by change A j d-A q d≠0; rw [pureA q jq.symm,sub_zero]; exact aj)
  have eq : B d k*(z k-z q)+B d l*(z l-z q)=0 := by
    rw [beta_order z (B d) q ij ik il jk jl kl,bi,bj] at beta0
    simpa using beta0
  have someB : B d k≠0∨B d l≠0 := by
    by_contra! zero
    apply bt
    rw [beta_order z (B d) j ij ik il jk jl kl,bi,bj,zero.1,zero.2]
    simp
  have rowpure (k l : Fin 4) (kl : k≠l)
      (ex : ∀ t : Fin 4,t=i∨t=j∨t=k∨t=l)
      (bl : B d l=0) : ∀ t,t≠k→B d t=0 := by
    intro t tk
    rcases ex t with h|h|h|h
    · exact h.symm ▸ bi
    · exact h.symm ▸ bj
    · exact False.elim (tk h)
    · exact h.symm ▸ bl
  rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl q with qi|qj|qk|ql
  · right
    right
    rw [qi] at eq
    have zki : z k-z i≠0 := sub_ne_zero.mpr (fun e=>ik (C.zd e).symm)
    have zli : z l-z i≠0 := sub_ne_zero.mpr (fun e=>il (C.zd e).symm)
    have bk : B d k≠0 := by
      intro z0
      rw [z0,zero_mul,zero_add] at eq
      exact (someB.resolve_left (not_not.mpr z0)) ((mul_eq_zero.mp eq).resolve_right zli)
    have bl : B d l≠0 := by
      intro z0
      rw [z0,zero_mul,add_zero] at eq
      exact mul_ne_zero bk zki eq
    have fk : f k≠j := C.no_target_at_row_if_missing_other hMin d inactive ij.symm aj bk bi bt
    have fl : f l≠j := C.no_target_at_row_if_missing_other hMin d inactive ij.symm aj bl bi bt
    let bscale := B d k/(z l-z i)
    have bsn : bscale≠0 := div_ne_zero bk zli
    have bk' : B d k=bscale*(z l-z i) := (div_mul_cancel₀ _ zli).symm
    have bl' : B d l=bscale*(z i-z k) := by
      apply mul_right_cancel₀ zli
      rw [bk'] at eq
      linear_combination eq
    have bz (t : Fin 4) (tk : t≠k) (tl : t≠l) : B d t=0 := by
      rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl t with e|e|e|e
      · exact e.symm ▸ bi
      · exact e.symm ▸ bj
      · exact False.elim (tk e)
      · exact False.elim (tl e)
    refine ⟨qi,fk,fl,⟨A j d,bscale,aj,bsn,?_,?_⟩⟩
    · exact pure_vec (fun t=>A t d) j pureA
    · intro t
      change B d t=bscale*((z l-z i)*e k t+(z i-z k)*e l t)
      rw [two_vec (B d) k l kl bz t,bk',bl']
      ring
  · exact False.elim (jq qj.symm)
  · left
    rw [qk,sub_self,mul_zero,zero_add] at eq
    have bl : B d l=0 := (mul_eq_zero.mp eq).resolve_right
      (sub_ne_zero.mpr (fun e=>kl (C.zd e).symm))
    have bk : B d k≠0 := someB.resolve_right (not_not.mpr bl)
    refine ⟨qk,C.no_target_at_row_if_missing_other hMin d inactive ij.symm aj bk bi bt,
      ⟨A j d,B d k,aj,bk,?_,?_⟩⟩
    · exact pure_vec (fun t=>A t d) j pureA
    · exact pure_vec (B d) k (rowpure k l kl (four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl) bl)
  · right
    left
    rw [ql,sub_self,mul_zero,add_zero] at eq
    have bk : B d k=0 := (mul_eq_zero.mp eq).resolve_right
      (sub_ne_zero.mpr (fun e=>kl (C.zd e)))
    have bl : B d l≠0 := someB.resolve_left (not_not.mpr bk)
    refine ⟨ql,C.no_target_at_row_if_missing_other hMin d inactive ij.symm aj bl bi bt,
      ⟨A j d,B d l,aj,bl,?_,?_⟩⟩
    · exact pure_vec (fun t=>A t d) j pureA
    · exact pure_vec (B d) l (rowpure l k kl.symm (four_exhaust (r:=i) (s:=j) (i:=l) (j:=k) ij il.symm jl.symm ik.symm jk.symm kl.symm) bk)

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.pure_column_type
