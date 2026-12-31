import SerialFour.Source33KindS
import SerialFour.CharThreeSource23Base
import SerialFour.FinalPartner

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure TypeSTraced (a : J) : Prop where
  trace_ne : (B*A) a a≠0
  a0 : A 0 a=0
  a1 : A 1 a≠0
  a2 : A 2 a=A 1 a
  a3 : A 3 a=0
  b0 : B a 0≠0
  b1 : B a 1=0
  b2 : B a 2= -B a 0
  b3 : B a 3=B a 0

theorem traced_unique_active (H : Source23.TraceInputs A B)
    (hMin : MinimumFailure A B) {a : J}
    (ht : (B*A) a a ≠ 0) {i j : Fin 4}
    (hi : A i a * B a i ≠ 0) (hj : A j a * B a j ≠ 0) : i=j :=
  H.unique a ht i j hi hj

theorem traced_two_columns (H : Source23.TraceInputs A B)
    (hMin : MinimumFailure A B) {a : J}
    (ht : (B*A) a a ≠ 0) :
    ∃ i j : Fin 4, i≠j ∧ A i a≠0 ∧ A j a≠0 :=
  H.twoA a ht

theorem traced_row_sparse (H : Source23.TraceInputs A B)
    (hMin : MinimumFailure A B) {a : J}
    (ht : (B*A) a a ≠ 0) : ∃ i, B a i = 0 :=
  H.sparseB a ht

theorem typeS_L_trace (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0)
    {d : J} (hd : IsL A d) : (B*A) d d=y A d*Y B d := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
  obtain ⟨hz,hw⟩ := hProp d hd
  rw [adapted_gram A B,hx,hz,hw]
  ring

theorem typeS_exists_L_traced (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a : J, IsL A a ∧ (B*A) a a≠0 := by
  have hs : ∑ d : J,y A d*Y B d = 1 := by
    simpa [Y,Matrix.one_apply] using sum_y_col A B hMin.1 0
  obtain ⟨a,ha⟩ : ∃ a : J,y A a*Y B a≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  exact ⟨a,haL,by rw [typeS_L_trace A B hMin h hProp haL]; exact ha⟩

/-- Any traced L donor with its W entry nonzero has precisely the
TypeS-traced shape, using singleton activity rather than an N2 partner. -/
theorem typeSTraced_of_L_W (H : Source23.TraceInputs A B) (hMin : MinimumFailure A B)
    {g a : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0)
    (haL : IsL A a) (haN : (B*A) a a≠0) (hW : W B a≠0) :
    TypeSTraced A B a := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have haX := (L_R_disjoint A B h hgPair a).resolve_left haL
  obtain ⟨haZ,hWU⟩ := hProp a haL
  have haB3 : B a 3=B a 0 := sub_eq_zero.mp haZ
  have hu := (mul_eq_zero.mp hWU).resolve_left hW
  have haB2 : B a 2≠0 := hW
  have haA2 : A 2 a=A 1 a := sub_eq_zero.mp hu
  have haB0 : B a 0≠0 := by
    have ht := haN
    rw [typeS_L_trace A B hMin h hProp haL] at ht
    exact (mul_ne_zero_iff.mp ht).2
  have haB1 : B a 1=0 := by
    obtain ⟨i,hi⟩ := traced_row_sparse A B H hMin haN
    fin_cases i <;> simp_all
  have haB2eq : B a 2= -B a 0 := by
    unfold X at haX
    rw [haB1,add_zero] at haX
    linear_combination haX
  have haA1 : A 1 a≠0 := by
    by_contra hn
    have haA2z := haA2.trans hn
    obtain ⟨i,j,hij,hi,hj⟩ := traced_two_columns A B H hMin haN
    have ha0 : A 0 a≠0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    have ha3 : A 3 a≠0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    exact (by decide : (0:Fin 4)≠3) (traced_unique_active A B H hMin haN
      (mul_ne_zero ha0 haB0) (mul_ne_zero ha3 (by rwa [haB3])))
  have haA2n : A 2 a≠0 := by rwa [haA2]
  have haA0 : A 0 a=0 := by
    by_contra hn
    exact (by decide : (0:Fin 4)≠2) (traced_unique_active A B H hMin haN
      (mul_ne_zero hn haB0) (mul_ne_zero haA2n haB2))
  have haA3 : A 3 a=0 := by
    by_contra hn
    exact (by decide : (3:Fin 4)≠2) (traced_unique_active A B H hMin haN
      (mul_ne_zero hn (by rwa [haB3])) (mul_ne_zero haA2n haB2))
  exact ⟨haN,haA0,haA1,haA2,haA3,haB0,haB1,haB2eq,haB3⟩

/-- If all traced L rows have W=0, they have the following common
row support. No neutral-trace witness is asserted in characteristic3. -/
structure TracedNoW (a : J) : Prop where
  L : IsL A a
  trace_ne : (B*A) a a≠0
  yne : Y B a≠0
  Xzero : X B a=0
  Wzero : W B a=0
  Zzero : Z B a=0
  b1 : B a 1= -B a 0
  b3 : B a 3=B a 0

theorem traced_noW_rows (hMin : MinimumFailure A B)
    {g a : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0)
    (haL : IsL A a) (haN : (B*A) a a≠0) (haW : W B a=0) :
    TracedNoW A B a := by
  have hp := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hx := (L_R_disjoint A B h hp a).resolve_left haL
  have hy : Y B a≠0 := by
    rw [typeS_L_trace A B hMin h hProp haL] at haN
    exact (mul_ne_zero_iff.mp haN).2
  have hb2 : B a 2=0 := haW
  have hb1 : B a 1= -B a 0 := by
    unfold X at hx
    rw [hb2,add_zero] at hx
    linear_combination hx
  have hz := (hProp a haL).1
  exact ⟨haL,haN,hy,hx,haW,hz,hb1,sub_eq_zero.mp hz⟩

/-- Literal row form of the tracezero L atoms with nonzero W. The
column inactivity is not inferred from tracezero alone. -/
structure RegularL (e : J) : Prop where
  L : IsL A e
  trace_zero : (B*A) e e=0
  Wne : W B e≠0
  Xzero : X B e=0
  Yzero : Y B e=0
  Zzero : Z B e=0
  uzero : u A e=0
  b0 : B e 0=0
  b1 : B e 1= -B e 2
  b3 : B e 3=0

theorem regular_L_data (hMin : MinimumFailure A B)
    {g e : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0)
    (heL : IsL A e) (heW : W B e≠0) (heT : (B*A) e e=0) :
    RegularL A B e := by
  have hp := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hx := (L_R_disjoint A B h hp e).resolve_left heL
  have hy : Y B e=0 := (mul_eq_zero.mp ((typeS_L_trace A B hMin h hProp heL).symm.trans heT)).resolve_left heL
  obtain ⟨hz,hw⟩ := hProp e heL
  have hu := (mul_eq_zero.mp hw).resolve_left heW
  have hb0 : B e 0=0 := hy
  have hb1 : B e 1= -B e 2 := by
    unfold X at hx
    rw [hb0,zero_add] at hx
    linear_combination hx
  have hb3 : B e 3=0 := (sub_eq_zero.mp hz).trans hb0
  exact ⟨heL,heT,heW,hx,hy,hz,hu,hb0,hb1,hb3⟩

theorem noW_gram_out {a e : J} (N : TracedNoW A B a) :
    (B*A) a e=Y B a*y A e := by
  rw [adapted_gram A B,N.Xzero,N.Wzero,N.Zzero]
  ring

theorem regular_gram_out {a e : J} (D : RegularL A B e) :
    (B*A) e a=W B e*u A a := by
  rw [adapted_gram A B,D.Xzero,D.Yzero,D.Zzero]
  ring

theorem regular_is_partner {a e : J} (N : TracedNoW A B a)
    (D : RegularL A B e) (hu : u A a≠0) : pairTerm (B*A) a e≠0 := by
  rw [pairTerm,D.trace_zero,mul_zero,zero_sub,noW_gram_out A B N,regular_gram_out A B D]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero N.yne D.L) (mul_ne_zero D.Wne hu))

/-- A genuine regular partner has zero column on both middle rows, and
both factors vanish at the traced donor's sole active center. The latter
uses the full senior support theorem in each orientation. -/
theorem regular_partner_support (hMin : MinimumFailure A B)
    {a e : J} {r : Fin 4} (N : TracedNoW A B a)
    (D : RegularL A B e) (hu : u A a≠0)
    (hr : A r a*B a r≠0) :
    A 1 e=0 ∧ A 2 e=0 ∧ A r e=0 ∧ B e r=0 := by
  have hT := regular_is_partner A B N D hu
  have heI : ∀ i,A i e*B e i=0 := by
    intro i
    by_contra hn
    exact hT (senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
      ⟨r,(mul_ne_zero_iff.mp hr).1,(mul_ne_zero_iff.mp hr).2⟩
      ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩)
  have heB2 : B e 2≠0 := D.Wne
  have heB1 : B e 1≠0 := by rw [D.b1]; exact neg_ne_zero.mpr heB2
  have heA1 := (mul_eq_zero.mp (heI 1)).resolve_right heB1
  have heA2 := (mul_eq_zero.mp (heI 2)).resolve_right heB2
  have harB : ∀ i : Fin 4, i≠2 → B a i≠0 := by
    intro i hi
    have hb0 : B a 0≠0 := N.yne
    fin_cases i <;> simp_all [N.b1,N.b3]
  have heAr : A r e=0 := by
    by_contra hn
    obtain ⟨j,H⟩ := center_row_partner A B hMin hr hT hn
    by_cases hj1 : j=1
    · exact heB2 (H.dPure 2 (by rw [hj1]; decide))
    · exact heB1 (H.dPure 1 (Ne.symm hj1))
  have heBr : B e r=0 := by
    by_contra hn
    obtain ⟨j,H⟩ := center_column_partner A B hMin hr hT hn
    obtain ⟨i,k,hri,hrk,hji,hjk,hik⟩ := PairData.exists_complement_pair r j H.ne
    by_cases hi2 : i=2
    · have hk2 : k≠2 := fun he=>hik (hi2.trans he.symm)
      exact harB k hk2 (H.gRest k hrk.symm hjk.symm).2
    · exact harB i hi2 (H.gRest i hri.symm hji.symm).2
  exact ⟨heA1,heA2,heAr,heBr⟩

/-- At least one regular mixed partner then forces all regular L
donors into the same actual atom direction, violating the column
identity. -/
theorem regular_L_proportional (hMin : MinimumFailure A B)
    {a d e : J} {r : Fin 4} (N : TracedNoW A B a)
    (D : RegularL A B d) (E : RegularL A B e) (hu : u A a≠0)
    (hr : A r a*B a r≠0) : e=d := by
  obtain ⟨hd1,hd2,hdr,hdBr⟩ := regular_partner_support A B hMin N D hu hr
  obtain ⟨he1,he2,her,heBr⟩ := regular_partner_support A B hMin N E hu hr
  have hdB2 : B d 2≠0 := D.Wne
  have heB2 : B e 2≠0 := E.Wne
  have hr1 : r≠1 := by intro he; rw [he,D.b1,neg_eq_zero] at hdBr; exact hdB2 hdBr
  have hr2 : r≠2 := by intro he; exact hdB2 (he ▸ hdBr)
  have hex : ∃ j : Fin 4, (r=0 ∧ j=3)∨(r=3 ∧ j=0) := by
    fin_cases r
    · exact ⟨3,Or.inl ⟨rfl,rfl⟩⟩
    · exact False.elim (hr1 rfl)
    · exact False.elim (hr2 rfl)
    · exact ⟨0,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨j,hj⟩ := hex
  have hdp : ∀ k,k≠j→A k d=0 := by
    intro k hk
    rcases hj with ⟨hr0,hj3⟩|⟨hr3,hj0⟩
    · subst r; subst j; fin_cases k <;> simp_all
    · subst r; subst j; fin_cases k <;> simp_all
  have hep : ∀ k,k≠j→A k e=0 := by
    intro k hk
    rcases hj with ⟨hr0,hj3⟩|⟨hr3,hj0⟩
    · subst r; subst j; fin_cases k <;> simp_all
    · subst r; subst j; fin_cases k <;> simp_all
  have hdj : A j d≠0 := by
    obtain ⟨k,hk⟩ := (minimum_bilateral A B hMin).1 d
    intro hz
    by_cases he : k=j
    · exact hk (he.symm ▸ hz)
    · exact hk (hdp k he)
  have hej : A j e≠0 := by
    obtain ⟨k,hk⟩ := (minimum_bilateral A B hMin).1 e
    intro hz
    by_cases he : k=j
    · exact hk (he.symm ▸ hz)
    · exact hk (hep k he)
  apply minimum_proportional_eq A B hMin (A j e*B e 2/(A j d*B d 2))
  ext k l
  change A k e*B e l=(A j e*B e 2/(A j d*B d 2))*(A k d*B d l)
  by_cases hk : k=j
  · subst k
    fin_cases l
    · simp [D.b0,E.b0]
    · change A j e*B e 1=(A j e*B e 2/(A j d*B d 2))*(A j d*B d 1)
      rw [D.b1,E.b1]
      field_simp [hdj,hdB2] <;> ring
    · change A j e*B e 2=(A j e*B e 2/(A j d*B d 2))*(A j d*B d 2)
      field_simp [hdj,hdB2] <;> ring
    · simp [D.b3,E.b3]
  · rw [hdp k hk,hep k hk]
    simp

theorem exists_L_traced_W (H : Source23.TraceInputs A B) (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a : J,IsL A a ∧ (B*A) a a≠0 ∧ W B a≠0 := by
  by_contra hFail
  have hw (d : J) (hdL : IsL A d) (ht : (B*A) d d≠0) : W B d=0 := by
    by_contra hn
    exact hFail ⟨d,hdL,ht,hn⟩
  obtain ⟨a,haL,haN⟩ := typeS_exists_L_traced A B hMin h hProp
  have N := traced_noW_rows A B hMin h hProp haL haN (hw a haL haN)
  obtain ⟨d,hdT⟩ := H.partner a haN
  have hdI : ∀ i,A i d*B d i=0 := by
    intro i
    by_contra hn
    exact hdT (senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
      (nonzero_trace_isActive A B haN)
      ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩)
  have hdTr : (B*A) d d=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm,hdI]
  have hProd : (B*A) a d * (B*A) d a≠0 := by
    simpa [pairTerm,hdTr] using hdT
  have hdL : IsL A d := by
    intro he
    exact (mul_ne_zero_iff.mp hProd).1 (by rw [noW_gram_out A B N,he,mul_zero])
  have hp := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hdX := (L_R_disjoint A B h hp d).resolve_left hdL
  have hdY := (mul_eq_zero.mp ((typeS_L_trace A B hMin h hProp hdL).symm.trans hdTr)).resolve_left hdL
  have hdZ := (hProp d hdL).1
  have hda : (B*A) d a=W B d*u A a := by
    rw [adapted_gram A B,hdX,hdY,hdZ]
    ring
  have hda_ne : W B d*u A a≠0 := by
    rw [←hda]
    exact (mul_ne_zero_iff.mp hProd).2
  obtain ⟨hdW,haU⟩ := mul_ne_zero_iff.mp hda_ne
  have D := regular_L_data A B hMin h hProp hdL hdW hdTr
  obtain ⟨r,hrA,hrB⟩ := nonzero_trace_isActive A B haN
  have hUnique (e : J) (heL : IsL A e) (heW : W B e≠0) : e=d := by
    have ht : (B*A) e e=0 := by
      by_contra hn
      exact heW (hw e heL hn)
    have E := regular_L_data A B hMin h hProp heL heW ht
    exact regular_L_proportional A B hMin N D E haU (mul_ne_zero hrA hrB)
  have hs : ∑ e : J,y A e*W B e=0 := by
    simpa [W,Matrix.one_apply] using sum_y_col A B hMin.1 2
  rw [Finset.sum_eq_single d] at hs
  · exact mul_ne_zero D.L D.Wne hs
  · intro e _ he
    by_contra hn
    obtain ⟨hL,hW⟩ := mul_ne_zero_iff.mp hn
    exact he (hUnique e hL hW)
  · simp

theorem exists_typeS_traced_of_inputs (H : Source23.TraceInputs A B) (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a : J, TypeSTraced A B a := by
  obtain ⟨a,haL,haN,haW⟩ := exists_L_traced_W A B H hMin h hProp
  exact ⟨a,typeSTraced_of_L_W A B H hMin h hProp haL haN haW⟩

#print axioms exists_L_traced_W
#print axioms exists_typeS_traced_of_inputs
end SerialFour.Source33
