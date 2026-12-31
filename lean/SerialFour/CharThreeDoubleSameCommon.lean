import SerialFour.DoubleSameCentersBase
import SerialFour.CharThreeScalar

open Matrix
open scoped BigOperators
namespace SerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

/-- The common-target pool consists of actual pure-column labels.
Only the two-dimensional row subspace is used below; no prescribed
nonzero magnitude of a Gram partner is assumed. -/
structure CommonPartner (d : J) : Prop where
  a2 : A 2 d ≠ 0
  aPure : ∀ k : Fin 4, k ≠ 2 → A k d = 0
  b2 : B d 2 = 0
  bSum : B d 0 + B d 1 = 0
  b3 : B d 3 ≠ 0

theorem common_partner_of_any (hM : MinimumFailure A B) {t : K}
    {g h n m q d : J} {i : Fin 4}
    (E : AtTwo A B t g 0) (F : AtTwo A B t h 1) (G : AtTwo A B t n 3)
    (H : AtThree A B t m) (Q : AtTwo A B t q i)
    (hT : pairTerm (B*A) q d ≠ 0) : CommonPartner (A:=A) (B:=B) d := by
  have hin := Q.partner_inactive hM hT
  have hi := Q.partner_col_center_zero hM hT
  obtain ⟨ha,hb⟩ := (Q.pair_ne_iff hin).mp hT
  have ha2 : A 2 d ≠ 0 := by simpa [hi] using ha
  have hPure := three_common_pure hM E F G hin ha2 hb
  have hb2 := (mul_eq_zero.mp (no_active_prod A B hin 2)).resolve_left ha2
  have ht : pairTerm (B*A) m d = 0 := by
    by_contra hn
    exact ha2 (H.partner_col_zero hM hn)
  have hmd : (B*A) m d ≠ 0 := by
    rw [H.gram_out,hPure 3 (by decide),sub_zero]
    exact mul_ne_zero H.rn ha2
  have hdm : (B*A) d m = 0 := by
    simp [pairTerm,gram_trace_zero_of_inactive A B hin,hmd] at ht
    exact ht
  have he : (B*A) d m = -H.c*t*(B d 0+B d 1) := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,H.col,vc3,hb2] <;> ring
  rw [he] at hdm
  have hs := (mul_eq_zero.mp hdm).resolve_left (mul_ne_zero (neg_ne_zero.mpr H.cn) H.tn)
  have hb3 : B d 3 ≠ 0 := by
    intro hz
    apply hb
    unfold beta
    rw [hz,mul_zero,add_zero]
    linear_combination -hs
  exact ⟨ha2,hPure,hb2,hs,hb3⟩

/-- The zero total Gram-pair mass in characteristic three gives two
different actual common partners. -/
theorem two_mixed_partners (hM : MinimumFailure A B) {g : J}
    (hExists : ∃ d, pairTerm (B*A) g d ≠ 0) :
    ∃ d e, d ≠ e ∧ pairTerm (B*A) g d ≠ 0 ∧ pairTerm (B*A) g e ≠ 0 := by
  obtain ⟨d,hd⟩ := hExists
  by_contra hn
  have hall : ∀ e, e ≠ d → pairTerm (B*A) g e = 0 := by
    intro e he
    by_contra ht
    exact hn ⟨d,e,he.symm,hd,ht⟩
  have hs : (∑ e : J,pairTerm (B*A) g e) = 0 := by
    rw [gram_pairTerm_sum A B hM.1,CharThree.three_zero,zero_mul]
  rw [Finset.sum_eq_single d] at hs
  · exact hd hs
  · intro e _ he
    exact hall e he
  · simp

/-- The literal differential atom needed in the three-common-target
case. Its second-singleton row coefficient is unrestricted. -/
structure FreeR (t : K) (f : J) : Prop where
  a0 : A 0 f ≠ 0
  a1 : A 1 f = 0
  a2 : A 2 f = 0
  a3 : A 3 f = 0
  b0 : B f 0 = 0
  b1 : B f 1 = (t-1)*B f 3
  b3 : B f 3 ≠ 0

theorem freeR_exists (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (hz : ∀ k, P.z k = zc t k)
    {g h n m : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (G : AtTwo A B t n 3) (H : AtThree A B t m) :
    ∃ f, FreeR (A:=A) (B:=B) t f := by
  have hs : (∑ f : J,(A 0 f-A 1 f)*B f 1) = -1 := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    change (A*B) 0 1-(A*B) 1 1 = -1
    rw [hM.1]
    simp [Matrix.one_apply]
  obtain ⟨f,hf⟩ : ∃ f : J, (A 0 f-A 1 f)*B f 1 ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun f _ => hn f)] at hs
    exact neg_ne_zero.mpr (one_ne_zero : (1:K)≠0) hs.symm
  have hd : A 0 f ≠ A 1 f := sub_ne_zero.mp (mul_ne_zero_iff.mp hf).1
  have hb1 : B f 1 ≠ 0 := (mul_ne_zero_iff.mp hf).2
  have hin : ¬IsActive A B f := by
    intro hact
    obtain ⟨i,j,c,_,_,_,ha⟩ := P.column_shape f hact
    apply hd
    simp only [ha,hz,zc] <;> rfl
  have ha1 := (mul_eq_zero.mp (no_active_prod A B hin 1)).resolve_right hb1
  have ha0 : A 0 f ≠ 0 := fun he => hd (he.trans ha1.symm)
  have hb0 := (mul_eq_zero.mp (no_active_prod A B hin 0)).resolve_left ha0
  have hg : pairTerm (B*A) g f = 0 := by
    by_contra hn
    exact ha0 ((common_partner_of_any hM E F G H E hn).aPure 0 (by decide))
  have hh : pairTerm (B*A) h f = 0 := by
    by_contra hn
    exact ha0 ((common_partner_of_any hM E F G H F hn).aPure 0 (by decide))
  have hbeta : beta B t f = 0 := by
    by_contra hn
    have hx0 : A 0 f-A 2 f = 0 := by
      by_contra he
      exact ((E.pair_ne_iff hin).mpr ⟨he,hn⟩) hg
    have hx1 : A 1 f-A 2 f = 0 := by
      by_contra he
      exact ((F.pair_ne_iff hin).mpr ⟨he,hn⟩) hh
    exact hd ((sub_eq_zero.mp hx0).trans (sub_eq_zero.mp hx1).symm)
  have hbrel : B f 1 = (t-1)*B f 3 := by
    unfold beta at hbeta
    rw [hb0] at hbeta
    linear_combination -hbeta
  have hb3 : B f 3 ≠ 0 := by
    intro hz
    exact hb1 (by rw [hbrel,hz,mul_zero])
  have ha3 := (mul_eq_zero.mp (no_active_prod A B hin 3)).resolve_right hb3
  have hT : pairTerm (B*A) m f = 0 := by
    by_contra hn
    have ha2 := H.partner_col_zero hM hn
    apply hn
    rw [H.pair_formula hin,ha2,ha3,sub_self]
    ring
  have ha2 : A 2 f = 0 := by
    by_cases hs : sumRow B f = 0
    · have hb2 : B f 2 = -t*B f 3 := by
        unfold sumRow at hs
        rw [hb0,hbrel] at hs
        linear_combination hs
      exact (mul_eq_zero.mp (no_active_prod A B hin 2)).resolve_right
        (hb2.symm ▸ mul_ne_zero (neg_ne_zero.mpr ht) hb3)
    · rw [H.pair_formula hin,hbeta,zero_add,ha3,sub_zero] at hT
      have hn : -H.c*H.r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr H.cn) H.rn
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hT).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr ht1.symm) hs))).resolve_left hn
  exact ⟨f,⟨ha0,ha1,ha2,ha3,hb0,hbrel,hb3⟩⟩

/-- Exact paired prefix and full determinant formulas for the differential
atom, with an arbitrary actual pure-column common partner. -/
theorem freeR_serial_data (hM : MinimumFailure A B)
    {t : K} {g m f d : J} (E : AtTwo A B t g 0) (H : AtThree A B t m)
    (R : FreeR (A:=A) (B:=B) t f) (D : CommonPartner (A:=A) (B:=B) d)
    (hB : (t-1)*B f 3*B d 3+(t*B f 3+B f 2)*B d 0 ≠ 0) : False := by
  have hr : (framePair A B g f).Reach 0 1 := by
    refine ⟨?_,Or.inl (Or.inl E.center.1)⟩
    change (A 0 g*A 1 f-A 0 f*A 1 g)*(B g 0*B f 1-B g 1*B f 0) ≠ 0
    simp [E.col,E.row,vc,diffRow,R.a1,R.b0,R.b1,E.cn,E.rn,R.a0,R.b3,
      sub_ne_zero.mpr E.tne]
  have h3A : (A.submatrix ![0,1,2] ![g,f,m]).det =
      E.c*A 0 f*H.c*(1-t) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply,E.col,H.col,vc,vc3,R.a1,R.a2] <;> ring
  have h3B : (B.submatrix ![g,f,m] ![0,1,2]).det =
      E.r*(t-1)*B f 3*H.r := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply,E.row,H.row,diffRow,R.b0,R.b1] <;> ring <;> simp
  have h3 : PairedTriple A B 0 1 2 g f m :=
    ⟨h3A.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero E.cn R.a0) H.cn) (sub_ne_zero.mpr H.tne.symm),
      h3B.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero E.rn (sub_ne_zero.mpr H.tne)) R.b3) H.rn⟩
  have h4A : (A.submatrix id ![g,f,m,d]).det =
      A 0 f*(t-1)*E.c*t*H.c*A 2 d := by
    rw [det_four]
    simp [Matrix.submatrix_apply,E.col,H.col,vc,vc3,R.a1,R.a2,R.a3,
      D.aPure 0 (by decide),D.aPure 1 (by decide),D.aPure 3 (by decide)] <;> ring
  have h4B : (B.submatrix ![g,f,m,d] id).det =
      E.r*H.r*((t-1)*B f 3*B d 3+(t*B f 3+B f 2)*B d 0) := by
    rw [det_four]
    simp [Matrix.submatrix_apply,E.row,H.row,diffRow,R.b0,R.b1,D.b2]
    linear_combination -E.r*H.r*(B f 2+B f 3)*D.bSum
  have h4 : PairedFull A B g f m d :=
    ⟨h4A.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero R.a0 (sub_ne_zero.mpr H.tne)) E.cn) H.tn) H.cn) D.a2,
      h4B.symm ▸ mul_ne_zero (mul_ne_zero E.rn H.rn) hB⟩
  exact minimum_noFlag A B hM
    (serialFlag_of_reached_chain4 (i:=0) (j:=1) (k:=2) (l:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hr h3 h4)

/-- A genuine full B minor exists for one of any two distinct common
partners. Otherwise their two-dimensional row coordinates are
proportional and so are their actual atoms. -/
theorem common_partner_choice (hM : MinimumFailure A B)
    {t : K} (ht1 : t ≠ 1) {f d e : J}
    (R : FreeR (A:=A) (B:=B) t f)
    (D : CommonPartner (A:=A) (B:=B) d) (E : CommonPartner (A:=A) (B:=B) e)
    (hne : d ≠ e) :
    ((t-1)*B f 3*B d 3+(t*B f 3+B f 2)*B d 0 ≠ 0) ∨
    ((t-1)*B f 3*B e 3+(t*B f 3+B f 2)*B e 0 ≠ 0) := by
  by_contra hn
  push_neg at hn
  obtain ⟨hd,he⟩ := hn
  let s := t*B f 3+B f 2
  have hs : s ≠ 0 := by
    intro hz
    change t*B f 3+B f 2 = 0 at hz
    rw [hz,zero_mul,add_zero] at hd
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht1) R.b3) D.b3 hd
  have hde : B e 0*B d 3 = B d 0*B e 3 := by
    apply mul_left_cancel₀ hs
    dsimp [s]
    linear_combination he * B d 3 - hd * B e 3
  have hde1 : B e 1*B d 3 = B d 1*B e 3 := by
    linear_combination -hde + E.bSum*B d 3 - D.bSum*B e 3
  apply hne
  symm
  apply minimum_proportional_eq A B hM (A 2 e * B e 3 / (A 2 d * B d 3))
  ext k l
  change A k e * B e l = (A 2 e * B e 3 / (A 2 d * B d 3)) * (A k d * B d l)
  by_cases hk : k=2
  · subst k
    fin_cases l
    · change A 2 e * B e 0 = (A 2 e * B e 3 / (A 2 d * B d 3)) * (A 2 d * B d 0)
      field_simp [D.a2,D.b3] <;>
        first | linear_combination A 2 e * A 2 d * hde | linear_combination A 2 e * hde
    · change A 2 e * B e 1 = (A 2 e * B e 3 / (A 2 d * B d 3)) * (A 2 d * B d 1)
      field_simp [D.a2,D.b3] <;>
        first | linear_combination A 2 e * A 2 d * hde1 | linear_combination A 2 e * hde1
    · simp [D.b2,E.b2]
    · change A 2 e * B e 3 = (A 2 e * B e 3 / (A 2 d * B d 3)) * (A 2 d * B d 3)
      field_simp [D.a2,D.b3] <;> ring
  · rw [D.aPure k hk,E.aPure k hk]
    simp

/-- Replaces the invalid comparison of nonzero 3t masses in char 3.
Two distinct actual partners and one differential donor give a serial
four flag. -/
theorem no_three_same_charThree (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t≠0) (ht1 : t≠1) (hz : ∀ k,P.z k=zc t k)
    {g h n m : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (G : AtTwo A B t n 3) (H : AtThree A B t m)
    (hExists : ∃ d,pairTerm (B*A) g d ≠ 0) : False := by
  obtain ⟨d,e,hne,hd,he⟩ := two_mixed_partners hM hExists
  have D := common_partner_of_any hM E F G H E hd
  have D' := common_partner_of_any hM E F G H E he
  obtain ⟨f,R⟩ := freeR_exists P hM ht ht1 hz E F G H
  rcases common_partner_choice hM ht1 R D D' hne with hx|hx
  · exact freeR_serial_data hM E H R D hx
  · exact freeR_serial_data hM E H R D' hx

#print axioms no_three_same_charThree
end
end SerialFour.FinalRanks.DoubleSame
