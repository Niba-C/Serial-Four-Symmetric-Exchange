import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonSupport

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Necessary two-column, one-row partner shape, including the precise
functional constraints on the other three centers. -/
theorem Chosen.two_column_type [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0)
    (bi : B d i=0) (ak : A k d≠0) :
    f l=i ∧ (f (f i)=k∨f (f i)=l) ∧ (f k=f i∨f k=l) ∧
    ∃ rho : K,rho≠0 ∧ ((f (f i)=k∨f k=f i) → rho=1) ∧
      HasRep A B d (Btype f i k l rho) := by
  let j := f i
  have ij : i≠j := (C.fl i).symm
  obtain ⟨ai,aj,bj,bt⟩ := C.partner_basic hMin i d inactive mixed
  have bk := (mul_eq_zero.mp (inactive k)).resolve_left ak
  have bl : B d l≠0 := by
    intro z0
    apply bt
    rw [beta_order z (B d) j ij ik il jk jl kl,bi,bj,bk,z0]
    simp
  have al := (mul_eq_zero.mp (inactive l)).resolve_right bl
  have pureB (t : Fin 4) (tl : t≠l) : B d t=0 := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl t with e|e|e|e
    · exact e.symm ▸ bi
    · exact e.symm ▸ bj
    · exact e.symm ▸ bk
    · exact False.elim (tl e)
  have betanz (t : Fin 4) (tl : t≠l) : beta z (B d) t≠0 := by
    rw [beta_pure z (B d) t l pureB]
    exact mul_ne_zero bl (sub_ne_zero.mpr (fun e=>tl (C.zd e).symm))
  have flj : f l≠j := by
    intro e
    have diff : A l d-A (f l) d≠0 := by rw [al,e,zero_sub]; exact neg_ne_zero.mpr aj
    have bz : beta z (B d) (f l)≠0 := by rw [e]; exact betanz j jl
    have H := C.center_row_Tsupport hMin l d ((C.mixed_iff l d inactive).mpr ⟨diff,bz⟩) bl
    exact ak (H.dPure k (by rw [e]; exact jk.symm))
  have flk : f l≠k := by
    intro e
    have diff : A l d-A (f l) d≠0 := by rw [al,e,zero_sub]; exact neg_ne_zero.mpr ak
    have bz : beta z (B d) (f l)≠0 := by rw [e]; exact betanz k kl
    have H := C.center_row_Tsupport hMin l d ((C.mixed_iff l d inactive).mpr ⟨diff,bz⟩) bl
    exact aj (H.dPure j (by rw [e]; exact jk))
  have fli : f l=i := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl (f l) with e|e|e|e
    · exact e
    · exact False.elim (flj e)
    · exact False.elim (flk e)
    · exact False.elim (C.fl l e)
  have not_i (t : Fin 4) (hat : A t d≠0) : f t≠i := by
    intro e
    have diff : A t d-A (f t) d≠0 := by rw [e,ai,sub_zero]; exact hat
    have bt0 := C.beta_zero_at_supported_col hMin d inactive t hat diff
    rw [e] at bt0
    exact betanz i il bt0
  have fj : f j=k∨f j=l := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl (f j) with e|e|e|e
    · exact False.elim (not_i j aj e)
    · exact False.elim (C.fl j e)
    · exact Or.inl e
    · exact Or.inr e
  have fk : f k=j∨f k=l := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl (f k) with e|e|e|e
    · exact False.elim (not_i k ak e)
    · exact Or.inl e
    · exact False.elim (C.fl k e)
    · exact Or.inr e
  let rho := A k d/A j d
  have rn : rho≠0 := div_ne_zero ak aj
  have forced (h : f j=k∨f k=j) : rho=1 := by
    have eq : A k d=A j d := by
      rcases h with e|e
      · by_contra ne
        have dz : A j d-A (f j) d≠0 := by rw [e]; exact sub_ne_zero.mpr (Ne.symm ne)
        have bt0 := C.beta_zero_at_supported_col hMin d inactive j aj dz
        rw [e] at bt0
        exact betanz k kl bt0
      · by_contra ne
        have dz : A k d-A (f k) d≠0 := by rw [e]; exact sub_ne_zero.mpr ne
        have bt0 := C.beta_zero_at_supported_col hMin d inactive k ak dz
        rw [e] at bt0
        exact betanz j jl bt0
    dsimp [rho]
    rw [eq,div_self aj]
  have pureA (t : Fin 4) (tj : t≠j) (tk : t≠k) : A t d=0 := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl t with e|e|e|e
    · exact e.symm ▸ ai
    · exact False.elim (tj e)
    · exact False.elim (tk e)
    · exact e.symm ▸ al
  refine ⟨fli,fj,fk,⟨rho,rn,forced,⟨A j d,B d l,aj,bl,?_,?_⟩⟩⟩
  · intro t
    change A t d=A j d*(e j t+rho*e k t)
    rw [two_vec (fun t=>A t d) j k jk pureA t]
    have z0 : A k d=A j d*rho := by
      dsimp [rho]
      calc
        A k d = 1 * A k d := by ring
        _ = (A j d * (A j d)⁻¹) * A k d := by rw [mul_inv_cancel₀ aj]
        _ = A j d * (A k d / A j d) := by rw [div_eq_mul_inv]; ring
    rw [z0]
    ring
  · exact pure_vec (B d) l pureB

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.two_column_type
