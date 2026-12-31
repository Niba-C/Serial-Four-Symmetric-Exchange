import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.DoubleSameCenters

open Matrix
open scoped BigOperators
namespace SerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

namespace AtDup
variable {t : K} {n : J}
theorem row2_zero (D : AtDup A B t n 3) : B n 2=0 := by
  have ha : A 2 n≠0 := by simp [D.col,zc,D.cn]
  by_contra hb
  exact (by decide : (2:Fin 4)≠3) (D.center.2 2 (mul_ne_zero ha hb))
end AtDup

theorem diff_inactive (P : NormalizedPlane A B) {t : K} (hz : ∀k,P.z k=zc t k)
    {f : J} (hd : A 0 f≠A 1 f) : ¬IsActive A B f := by
  intro hf
  obtain ⟨i,j,c,_,_,_,ha⟩:=P.column_shape f hf
  apply hd
  simp only [ha,hz,zc] <;> rfl

theorem duplicate_sum_nonzero {f : J} (hin : ¬IsActive A B f)
    (hd : A 0 f≠A 1 f) (hb : B f 0≠0∨B f 1≠0) :
    B f 0+B f 1≠0 := by
  intro hs
  rcases hb with h0|h1
  · have ha0 : A 0 f=0 := (mul_eq_zero.mp (no_active_prod A B hin 0)).resolve_right h0
    have ha1 : A 1 f≠0 := fun he=>hd (ha0.trans he.symm)
    have hb1 : B f 1=0 := (mul_eq_zero.mp (no_active_prod A B hin 1)).resolve_left ha1
    rw [hb1,add_zero] at hs
    exact h0 hs
  · have ha1 : A 1 f=0 := (mul_eq_zero.mp (no_active_prod A B hin 1)).resolve_right h1
    have ha0 : A 0 f≠0 := fun he=>hd (he.trans ha1.symm)
    have hb0 : B f 0=0 := (mul_eq_zero.mp (no_active_prod A B hin 0)).resolve_left ha0
    rw [hb0,zero_add] at hs
    exact h1 hs

theorem diff_beta_zero (hM : MinimumFailure A B) {t : K} {g h f : J}
    (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (hin : ¬IsActive A B f) (hd : A 0 f≠A 1 f)
    (hb : B f 0≠0∨B f 1≠0) : beta B t f=0 := by
  have hg : pairTerm (B*A) g f=0 := by
    by_contra hT
    have S:=partner_shape hM E F (by decide) (by decide) (by decide) hT
    rcases S.either with H|H
    · exact hd ((H 0 (by decide)).trans (H 1 (by decide)).symm)
    · exact hb.elim (fun hn=>hn H.2.2.1) (fun hn=>hn H.2.2.2)
  have hh : pairTerm (B*A) h f=0 := by
    by_contra hT
    have S:=partner_shape hM F E (by decide) (by decide) (by decide) hT
    rcases S.either with H|H
    · exact hd ((H 0 (by decide)).trans (H 1 (by decide)).symm)
    · exact hb.elim (fun hn=>hn H.2.2.2) (fun hn=>hn H.2.2.1)
  by_contra hn
  have hx0 : A 0 f-A 2 f=0 := by
    by_contra h
    exact ((E.pair_ne_iff hin).mpr ⟨h,hn⟩) hg
  have hx1 : A 1 f-A 2 f=0 := by
    by_contra h
    exact ((F.pair_ne_iff hin).mpr ⟨h,hn⟩) hh
  exact hd ((sub_eq_zero.mp hx0).trans (sub_eq_zero.mp hx1).symm)

theorem diff_pair_three_zero (hM : MinimumFailure A B) {t : K} {n f : J}
    (G : AtThree A B t n) (hin : ¬IsActive A B f)
    (hd : A 0 f≠A 1 f) (hb : B f 0≠0∨B f 1≠0) (hbeta : beta B t f=0) :
    pairTerm (B*A) n f=0 := by
  by_contra hT
  have ha2:=G.partner_col_zero hM hT
  have hb2 : B f 2=0 := by
    by_contra hn
    have H:=G.partner_pure_if_row_center hM hT hn
    exact hd ((H.dPure 0 (by decide)).trans (H.dPure 1 (by decide)).symm)
  have ha3 : A 3 f≠0 := by
    intro hz
    have he : pairTerm (B*A) n f=0 := by rw [G.pair_formula hin,ha2,hz]; ring
    exact hT he
  have hb3 : B f 3=0 := (mul_eq_zero.mp (no_active_prod A B hin 3)).resolve_left ha3
  have he : B f 0+B f 1=0 := by
    unfold beta at hbeta
    rw [hb3,mul_zero,add_zero] at hbeta
    linear_combination -hbeta
  exact duplicate_sum_nonzero hin hd hb he

theorem diff_pair_dup_zero (hM : MinimumFailure A B) {t : K} {n f : J}
    (G : AtDup A B t n 3) (hin : ¬IsActive A B f)
    (hd : A 0 f≠A 1 f) (hb : B f 0≠0∨B f 1≠0) (hbeta : beta B t f=0) :
    pairTerm (B*A) n f=0 := by
  by_contra hT
  have hb3 : B f 3=0 := by
    by_contra hn
    obtain ⟨j,H⟩:=center_column_partner A B hM G.center.1 hT hn
    by_cases hj0 : j=0
    · exact (H.gRest 1 (by decide) (by rw [hj0]; decide)).1 (by simp [G.col,zc])
    · exact (H.gRest 0 (by decide) (Ne.symm hj0)).1 (by simp [G.col,zc])
  have he : B f 0+B f 1=0 := by
    unfold beta at hbeta
    rw [hb3,mul_zero,add_zero] at hbeta
    linear_combination -hbeta
  exact duplicate_sum_nonzero hin hd hb he

theorem nonzero_sum_restrict (hM : MinimumFailure A B) {t : K} {g h f : J}
    (G : AtThree A B t g) (D : AtDup A B t h 3)
    (hin : ¬IsActive A B f) (hd : A 0 f≠A 1 f)
    (hb : B f 0≠0∨B f 1≠0) (hbeta : beta B t f=0) (hs : sumRow B f≠0) :
    A 2 f=0∧A 3 f=0∧B h 0*A 0 f+B h 1*A 1 f=0 := by
  have hT := diff_pair_three_zero hM G hin hd hb hbeta
  have hrel : A 2 f=A 3 f := by
    rw [G.pair_formula hin,hbeta,zero_add] at hT
    have hn : -G.c*G.r≠0 := mul_ne_zero (neg_ne_zero.mpr G.cn) G.rn
    have he : -G.c*G.r*(A 2 f-A 3 f)=0 :=
      (mul_eq_zero.mp hT).resolve_right (mul_ne_zero (sub_ne_zero.mpr G.tne.symm) hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  have h2 : A 2 f=0 := by
    by_contra hn
    have h3 : A 3 f≠0 := fun hz=>hn (hrel.trans hz)
    have hb3 : B f 3=0 := (mul_eq_zero.mp (no_active_prod A B hin 3)).resolve_left h3
    have he : B f 0+B f 1=0 := by
      unfold beta at hbeta
      rw [hb3,mul_zero,add_zero] at hbeta
      linear_combination -hbeta
    exact duplicate_sum_nonzero hin hd hb he
  have h3 : A 3 f=0 := hrel.symm.trans h2
  have ht:=diff_pair_dup_zero hM D hin hd hb hbeta
  have hfh : (B*A) f h≠0 := by
    rw [D.gram_in,hbeta,zero_add]
    exact mul_ne_zero D.cn hs
  have hhf : (B*A) h f=0 := by
    simp [pairTerm,gram_trace_zero_of_inactive A B hin,hfh] at ht
    exact ht
  exact ⟨h2,h3,by simpa [Matrix.mul_apply,Fin.sum_univ_four,h2,h3] using hhf⟩

/-- The necessary inactive differential atom with column at one of
the two duplicate sites and row supported on all the others. -/
structure RAtom (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (t : K) (f : J) (i j : Fin 4) : Prop where
  col_ne : A i f≠0
  col_pure : ∀k,k≠i→A k f=0
  row_i : B f i=0
  row_j : B f j=(t-1)*B f 3
  row_2 : B f 2= -t*B f 3
  row_3 : B f 3≠0

theorem zero_sum_R {t : K} (ht : t≠0) (ht1 : t≠1) {f : J}
    (hin : ¬IsActive A B f) (hd : A 0 f≠A 1 f) (hb : B f 0≠0∨B f 1≠0)
    (hbeta : beta B t f=0) (hs : sumRow B f=0) :
    RAtom A B t f 0 1∨RAtom A B t f 1 0 := by
  have hbSum : B f 0+B f 1=(t-1)*B f 3 := by
    unfold beta at hbeta
    linear_combination -hbeta
  have hb2 : B f 2= -t*B f 3 := by
    unfold sumRow at hs
    linear_combination hs-hbSum
  have hb3 : B f 3≠0 := by
    intro h
    rw [h,mul_zero] at hbSum
    exact duplicate_sum_nonzero hin hd hb hbSum
  have hb2n : B f 2≠0 := by
    rw [hb2]
    exact mul_ne_zero (neg_ne_zero.mpr ht) hb3
  have ha2 := (mul_eq_zero.mp (no_active_prod A B hin 2)).resolve_right hb2n
  have ha3 := (mul_eq_zero.mp (no_active_prod A B hin 3)).resolve_right hb3
  rcases hb with hb0|hb1
  · have ha0 := (mul_eq_zero.mp (no_active_prod A B hin 0)).resolve_right hb0
    have ha1 : A 1 f≠0 := by intro he; exact hd (ha0.trans he.symm)
    have hb1 := (mul_eq_zero.mp (no_active_prod A B hin 1)).resolve_left ha1
    right
    refine ⟨ha1,?_,hb1,?_,hb2,hb3⟩
    · intro k hk
      fin_cases k
      · exact ha0
      · exact False.elim (hk rfl)
      · exact ha2
      · exact ha3
    · simpa [hb1] using hbSum
  · have ha1 := (mul_eq_zero.mp (no_active_prod A B hin 1)).resolve_right hb1
    have ha0 : A 0 f≠0 := by intro he; exact hd (he.trans ha1.symm)
    have hb0 := (mul_eq_zero.mp (no_active_prod A B hin 0)).resolve_left ha0
    left
    refine ⟨ha0,?_,hb0,?_,hb2,hb3⟩
    · intro k hk
      fin_cases k
      · exact False.elim (hk rfl)
      · exact ha1
      · exact ha2
      · exact ha3
    · simpa [hb0] using hbSum

theorem identity_diff_donor (hM : MinimumFailure A B) (i : Fin 4) (hi : i=0∨i=1) :
    ∃f,A 0 f≠A 1 f∧B f i≠0 := by
  have hs : (∑ f,(A 0 f-A 1 f)*B f i)=(A*B) 0 i-(A*B) 1 i := by
    simp [Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib]
  have hs' : (∑ f,(A 0 f-A 1 f)*B f i)≠0 := by
    rw [hs,hM.1]
    rcases hi with h|h
    · subst i; simp [Matrix.one_apply]
    · subst i; simp [Matrix.one_apply]
  by_contra hn
  push_neg at hn
  apply hs'
  apply Fintype.sum_eq_zero
  intro f
  by_cases h : A 0 f=A 1 f
  · simp [h]
  · simp [hn f h]

theorem choose_R (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t≠0) (ht1 : t≠1) (hz : ∀k,P.z k=zc t k)
    {g h n m : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (G : AtThree A B t n) (D : AtDup A B t m 3) :
    ∃ f,RAtom A B t f 0 1∨RAtom A B t f 1 0 := by
  obtain ⟨p,hp,hpb⟩:=identity_diff_donor hM 0 (Or.inl rfl)
  obtain ⟨q,hq,hqb⟩:=identity_diff_donor hM 1 (Or.inr rfl)
  have hpin:=diff_inactive P hz hp
  have hqin:=diff_inactive P hz hq
  have hpbeta:=diff_beta_zero hM E F hpin hp (Or.inl hpb)
  have hqbeta:=diff_beta_zero hM E F hqin hq (Or.inr hqb)
  by_cases hps : sumRow B p=0
  · exact ⟨p,zero_sum_R ht ht1 hpin hp (Or.inl hpb) hpbeta hps⟩
  by_cases hqs : sumRow B q=0
  · exact ⟨q,zero_sum_R ht ht1 hqin hq (Or.inr hqb) hqbeta hqs⟩
  obtain ⟨hp2,hp3,hpe⟩:=nonzero_sum_restrict hM G D hpin hp (Or.inl hpb) hpbeta hps
  obtain ⟨hq2,hq3,hqe⟩:=nonzero_sum_restrict hM G D hqin hq (Or.inr hqb) hqbeta hqs
  have hp0 : A 0 p=0 := (mul_eq_zero.mp (no_active_prod A B hpin 0)).resolve_right hpb
  have hp1 : A 1 p≠0 := fun h=>hp (hp0.trans h.symm)
  have hq1 : A 1 q=0 := (mul_eq_zero.mp (no_active_prod A B hqin 1)).resolve_right hqb
  have hq0 : A 0 q≠0 := fun h=>hq (h.trans hq1.symm)
  have hm1 : B m 1=0 := by
    rw [hp0,mul_zero,zero_add] at hpe
    exact (mul_eq_zero.mp hpe).resolve_right hp1
  have hm0 : B m 0=0 := by
    rw [hq1,mul_zero,add_zero] at hqe
    exact (mul_eq_zero.mp hqe).resolve_right hq0
  have he:=D.sum
  unfold sumRow at he
  rw [hm0,hm1,D.row2_zero] at he
  have hm3 : B m 3=0 := by simpa using he
  exact False.elim ((mul_ne_zero_iff.mp D.center.1).2 hm3)

end
end SerialFour.FinalRanks.DoubleSame

#print axioms SerialFour.FinalRanks.DoubleSame.choose_R
