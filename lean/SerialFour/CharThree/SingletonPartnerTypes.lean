import SerialFour.CharThree.SingletonFacts

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem Chosen.pure_column_type_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i k l : Fin 4) (d : J)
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
  obtain ⟨ai,aj,bj,bt⟩ := C.partner_basic_c3 F i d inactive mixed
  have pureA (t : Fin 4) (tj : t≠j) : A t d=0 := by
    rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl t with eq|eq|eq|eq
    · exact eq.symm ▸ ai
    · exact False.elim (tj eq)
    · exact eq.symm ▸ ak
    · exact eq.symm ▸ al
  have beta0 : beta z (B d) q=0 := C.beta_zero_at_supported_col_c3 F d inactive j aj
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
    have fk : f k≠j := C.no_target_at_row_if_missing_other_c3 F d inactive ij.symm aj bk bi bt
    have fl : f l≠j := C.no_target_at_row_if_missing_other_c3 F d inactive ij.symm aj bl bi bt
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
    refine ⟨qk,C.no_target_at_row_if_missing_other_c3 F d inactive ij.symm aj bk bi bt,
      ⟨A j d,B d k,aj,bk,?_,?_⟩⟩
    · exact pure_vec (fun t=>A t d) j pureA
    · exact pure_vec (B d) k (rowpure k l kl (four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ik.symm jk.symm il.symm jl.symm kl) bl)
  · right
    left
    rw [ql,sub_self,mul_zero,add_zero] at eq
    have bk : B d k=0 := (mul_eq_zero.mp eq).resolve_right
      (sub_ne_zero.mpr (fun e=>kl (C.zd e)))
    have bl : B d l≠0 := someB.resolve_left (not_not.mpr bk)
    refine ⟨ql,C.no_target_at_row_if_missing_other_c3 F d inactive ij.symm aj bl bi bt,
      ⟨A j d,B d l,aj,bl,?_,?_⟩⟩
    · exact pure_vec (fun t=>A t d) j pureA
    · exact pure_vec (B d) l (rowpure l k kl.symm (four_exhaust (r:=i) (s:=j) (i:=l) (j:=k) ij il.symm jl.symm ik.symm jk.symm kl.symm) bk)


theorem Chosen.two_column_type_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0)
    (bi : B d i=0) (ak : A k d≠0) :
    f l=i ∧ (f (f i)=k∨f (f i)=l) ∧ (f k=f i∨f k=l) ∧
    ∃ rho : K,rho≠0 ∧ ((f (f i)=k∨f k=f i) → rho=1) ∧
      HasRep A B d (Btype f i k l rho) := by
  let j := f i
  have ij : i≠j := (C.fl i).symm
  obtain ⟨ai,aj,bj,bt⟩ := C.partner_basic_c3 F i d inactive mixed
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
    have H := C.center_row_Tsupport_c3 F l d ((C.mixed_iff l d inactive).mpr ⟨diff,bz⟩) bl
    exact ak (H.dPure k (by rw [e]; exact jk.symm))
  have flk : f l≠k := by
    intro e
    have diff : A l d-A (f l) d≠0 := by rw [al,e,zero_sub]; exact neg_ne_zero.mpr ak
    have bz : beta z (B d) (f l)≠0 := by rw [e]; exact betanz k kl
    have H := C.center_row_Tsupport_c3 F l d ((C.mixed_iff l d inactive).mpr ⟨diff,bz⟩) bl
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
    have bt0 := C.beta_zero_at_supported_col_c3 F d inactive t hat diff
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
        have bt0 := C.beta_zero_at_supported_col_c3 F d inactive j aj dz
        rw [e] at bt0
        exact betanz k kl bt0
      · by_contra ne
        have dz : A k d-A (f k) d≠0 := by rw [e]; exact sub_ne_zero.mpr ne
        have bt0 := C.beta_zero_at_supported_col_c3 F d inactive k ak dz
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


theorem Chosen.C_rep_of_cancel_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i v w : Fin 4) (d : J)
    (iv : i≠v) (iw : i≠w) (jv : f i≠v) (jw : f i≠w) (vw : v≠w)
    (inactive : ∀ t,A t d*B d t=0)
    (mixed : pairTerm (B*A) (n i) d≠0) (bi : B d i≠0)
    (can : (z i-z (f i))*B d i+(z v-z (f i))*B d v=0) :
    (f (f i)=i∨f (f i)=v) ∧ HasRep A B d (Ctype z f i v w) := by
  let j := f i
  let q := f j
  have ij : i≠j := (C.fl i).symm
  have jq : j≠q := (C.fl j).symm
  have H := C.center_row_Tsupport_c3 F i d mixed bi
  have aj : A j d≠0 := H.dAj
  have pj : ∀ t,t≠j→A t d=0 := H.dPure
  have bj : B d j=0 := H.dBj
  have beta0 : beta z (B d) q=0 := C.beta_zero_at_supported_col_c3 F d inactive j aj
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

theorem Chosen.reachable_type_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0)
    (bi : B d i≠0) :
    ((f (f i)=i∨f (f i)=k) ∧ HasRep A B d (Ctype z f i k l)) ∨
    ((f (f i)=i∨f (f i)=l) ∧ HasRep A B d (Ctype z f i l k)) := by
  obtain ⟨v,vi,can⟩ := F.columnCancel (C.active_at i) mixed bi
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
  · exact Or.inl (C.C_rep_of_cancel_c3 F i k l d ik il jk jl kl inactive mixed bi (e ▸ can'))
  · exact Or.inr (C.C_rep_of_cancel_c3 F i l k d il ik jl jk kl.symm inactive mixed bi (e ▸ can'))


theorem Chosen.partner_types_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i k l : Fin 4) (d : J)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l)
    (inactive : ∀ t,A t d*B d t=0) (mixed : pairTerm (B*A) (n i) d≠0) :
    PartnerTypes A B z f i k l d := by
  by_cases bi : B d i=0
  · by_cases ak : A k d=0
    · by_cases al : A l d=0
      · rcases C.pure_column_type_c3 F i k l d ik il jk jl kl inactive mixed bi ak al with T|T|T
        · exact Or.inl T
        · exact Or.inr (Or.inl T)
        · exact Or.inr (Or.inr (Or.inl T))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (C.two_column_type_c3 F i l k d il ik jl jk kl.symm inactive mixed bi al)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (C.two_column_type_c3 F i k l d ik il jk jl kl inactive mixed bi ak))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (C.reachable_type_c3 F i k l d ik il jk jl kl inactive mixed bi)))))

theorem Chosen.exists_type_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i k l : Fin 4)
    (ik : i≠k) (il : i≠l) (jk : f i≠k) (jl : f i≠l) (kl : k≠l) :
    ∃ d : J,PartnerTypes A B z f i k l d := by
  obtain ⟨d,mixed,inactive⟩ := C.exists_partner_c3 F i
  exact ⟨d,C.partner_types_c3 F i k l d ik il jk jl kl inactive mixed⟩



#print axioms Chosen.pure_column_type_c3
#print axioms Chosen.two_column_type_c3
#print axioms Chosen.reachable_type_c3
#print axioms Chosen.partner_types_c3
#print axioms Chosen.exists_type_c3
end
end SerialFour.FinalCert
