import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleSameBase

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

/-- Center 2 choosing the other singleton 3. -/
structure AtThree (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (t : K) (g : J) where
  c : K
  r : K
  cn : c≠0
  rn : r≠0
  tn : t≠0
  tne : t≠1
  col : ∀ k,A k g=c*vc3 t k
  row : ∀ k,B g k=r*diffRow 2 3 k

/-- The center i (2 or 3) chooses the duplicate class {0,1}. -/
structure AtDup (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (t : K) (g : J) (i : Fin 4) where
  c : K
  cn : c≠0
  center : Centered A B g i
  col : ∀ k,A k g=c*zc t k
  sum : sumRow B g=0

namespace AtThree
variable {t : K} {g : J}
variable (E : AtThree A B t g)
include E

theorem center : Centered A B g 2 := by
  refine ⟨?_,?_⟩
  · simp [E.col,E.row,vc3,diffRow,E.cn,E.rn,sub_ne_zero.mpr E.tne.symm]
  · intro k hk
    fin_cases k <;> simp_all [E.col,E.row,vc3,diffRow]

theorem active : IsActive A B g := E.center.active A B

theorem gram_out (d : J) : (B*A) g d=E.r*(A 2 d-A 3 d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,E.row,diffRow] <;> ring

theorem gram_in (d : J) : (B*A) d g=E.c*(beta B t d+(1-t)*sumRow B d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,E.col,vc3,beta,sumRow] <;> ring

theorem pair_formula {d : J} (hd : ¬IsActive A B d) :
    pairTerm (B*A) g d= -E.c*E.r*(A 2 d-A 3 d)*(beta B t d+(1-t)*sumRow B d) := by
  simp [pairTerm,gram_trace_zero_of_inactive A B hd,E.gram_in,E.gram_out] <;> ring

theorem partner_col_zero (hM : MinimumFailure A B) {d : J}
    (hT : pairTerm (B*A) g d≠0) : A 2 d=0 := by
  by_contra hn
  obtain ⟨j,H⟩:=center_row_partner A B hM E.center.1 hT hn
  by_cases hj0 : j=0
  · exact (H.gRest 1 (by decide) (by rw [hj0]; decide)).1 (by simp [E.row,diffRow])
  · exact (H.gRest 0 (by decide) (Ne.symm hj0)).1 (by simp [E.row,diffRow])

theorem partner_pure_if_row_center (hM : MinimumFailure A B) {d : J}
    (hT : pairTerm (B*A) g d≠0) (hb : B d 2≠0) :
    CenterColumnPartner A B g d 2 3 := by
  obtain ⟨j,H⟩:=center_column_partner A B hM E.center.1 hT hb
  have he : j=3 := by
    fin_cases j
    · exfalso; exact mul_ne_zero E.cn (neg_ne_zero.mpr E.tn) (by simpa [E.col,vc3] using H.gAj)
    · exfalso; exact mul_ne_zero E.cn (neg_ne_zero.mpr E.tn) (by simpa [E.col,vc3] using H.gAj)
    · exact False.elim (H.ne rfl)
    · rfl
  exact he ▸ H
end AtThree

namespace AtDup
variable {t : K} {g : J} {i : Fin 4}
variable (E : AtDup A B t g i)
include E

theorem gram_in (d : J) : (B*A) d g=E.c*(beta B t d+sumRow B d) := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,E.col,zc,beta,sumRow] <;> ring
end AtDup

theorem dup_or_three (P : NormalizedPlane A B) {t : K}
    (ht : t≠0) (ht1 : t≠1) (hz : ∀k,P.z k=zc t k)
    {g : J} (H : Centered A B g 2) :
    Nonempty (AtDup A B t g 2) ∨ Nonempty (AtThree A B t g) := by
  obtain ⟨i,j,c,hi,hij,hc,ha⟩:=P.column_shape g (H.active A B)
  have hi2 : i=2 := (hi.2 2 H.1).symm
  subst i
  have hsum:=P.row_sum g (H.active A B)
  rw [Fin.sum_univ_four] at hsum
  have hsum' : sumRow B g=0:=hsum
  fin_cases j
  · left
    exact ⟨⟨c,hc,H,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩
  · left
    exact ⟨⟨c,hc,H,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩
  · exact False.elim (hij rfl)
  · right
    have h0 : B g 0=0 := P.row_support A B H hc ha 0 (by decide) (by simp [hz,zc,ht,ht.symm])
    have h1 : B g 1=0 := P.row_support A B H hc ha 1 (by decide) (by simp [hz,zc,ht,ht.symm])
    have hn : B g 2≠0 := (mul_ne_zero_iff.mp H.1).2
    have h3 : B g 3= -B g 2 := by simp [h0,h1] at hsum; linear_combination hsum
    exact ⟨⟨c,B g 2,hc,hn,ht,ht1,fun k=>by rw [ha,hz,hz]; fin_cases k <;> simp [zc,vc3],
      fun k=>by fin_cases k <;> simp [diffRow,h0,h1,h3]⟩⟩

/-- Any mixed partner of one of the duplicate centers has a nonzero
column at 2, but misses two other column coordinates. Hence its
mixed determinant with any donor centered at 2 is zero. -/
theorem mixedshape_zero_at_two (hM : MinimumFailure A B)
    {n d : J} {i j : Fin 4} (hn : Centered A B n 2) (hi3 : i≠3)
    (D : MixedShape A B d i j) :
    pairTerm (B*A) n d=0 := by
  by_contra hT
  obtain ⟨k,H⟩:=center_row_partner A B hM hn.1 hT D.A2
  have ha3 : A 3 d=0 := by
    rcases D.either with h|h
    · exact h 3 (by decide)
    · exact h.2.1
  by_cases hik : i=k
  · exact (H.dRest 3 (fun h=>hi3 (hik.trans h.symm))) ha3
  · exact (H.dRest i hik) D.Ai

theorem center_two_not_dup (hM : MinimumFailure A B) {t : K} (ht : t≠0)
    {g h n : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (D : AtDup A B t n 2) : False := by
  have hb3 : B n 3=0 := by
    have ha : A 3 n=D.c*t := by simp [D.col,zc]
    have hna : A 3 n≠0 := by rw [ha]; exact mul_ne_zero D.cn ht
    by_contra hn
    exact (by decide : (3:Fin 4)≠2) (D.center.2 3 (mul_ne_zero hna hn))
  have hb2 : B n 2≠0 := (mul_ne_zero_iff.mp D.center.1).2
  have hmix {p : J} {i j : Fin 4} (hij : i≠j) (hi2 : i≠2) (hj2 : j≠2)
      (hi3 : i≠3) (hj3 : j≠3)
      (S : MixedShape A B p i j) (hin : ¬IsActive A B p) : B n j= -B n 2 := by
    have hT:=mixedshape_zero_at_two hM D.center hi3 S
    have hgn : (B*A) p n≠0 := by
      have he : (B*A) p n=D.c*t*B p 3 := by
        simp [Matrix.mul_apply,Fin.sum_univ_four,D.col,zc,S.B2] <;> ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero D.cn ht) S.B3
    have hng : (B*A) n p=0 := by
      simp [pairTerm,gram_trace_zero_of_inactive A B hin,hgn] at hT
      exact hT
    rcases S.either with H|H
    · have he : (B*A) n p=B n 2*A 2 p := by
        simp [Matrix.mul_apply,Fin.sum_univ_four,H 0 (by decide),H 1 (by decide),H 3 (by decide)]
      rw [he] at hng
      exact False.elim (mul_ne_zero hb2 S.A2 hng)
    · have he : (B*A) n p=(B n j+B n 2)*A 2 p := by
        have hiD : i=0∨i=1 := by fin_cases i <;> simp_all
        have hjD : j=0∨j=1 := by fin_cases j <;> simp_all
        rcases hiD with rfl|rfl <;> rcases hjD with rfl|rfl
        · exact False.elim (hij rfl)
        · rw [Matrix.mul_apply,Fin.sum_univ_four,S.Ai,H.1,H.2.1]; ring
        · rw [Matrix.mul_apply,Fin.sum_univ_four,S.Ai,H.1,H.2.1]; ring
        · exact False.elim (hij rfl)
      rw [he] at hng
      have hz:= (mul_eq_zero.mp hng).resolve_right S.A2
      linear_combination hz
  obtain ⟨p,hp⟩:=E.exists_partner hM
  obtain ⟨q,hq⟩:=F.exists_partner hM
  have Sp:=partner_shape hM E F (by decide) (by decide) (by decide) hp
  have Sq:=partner_shape hM F E (by decide) (by decide) (by decide) hq
  have h1:=hmix (i:=0) (j:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
    Sp (E.partner_inactive hM hp)
  have h0:=hmix (i:=1) (j:=0) (by decide) (by decide) (by decide) (by decide) (by decide)
    Sq (F.partner_inactive hM hq)
  have he:=D.sum
  unfold sumRow at he
  rw [h0,h1,hb3] at he
  have hz : B n 2=0 := by linear_combination -he
  exact hb2 hz

theorem choose_three (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t≠0) (ht1 : t≠1) (hz : ∀k,P.z k=zc t k)
    {g h : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1) :
    ∃n,Nonempty (AtThree A B t n) := by
  obtain ⟨n,hn⟩:=centered_exists A B hM.1 P.n1 2
  rcases dup_or_three P ht ht1 hz hn with H|H
  · obtain ⟨N⟩:=H
    exact False.elim (center_two_not_dup hM ht E F N)
  · exact ⟨n,H⟩

/-- If all three non-target centers choose singleton 2, any mixed
partner of any of them must have its column pure at 2. -/
theorem three_common_pure (hM : MinimumFailure A B) {t : K}
    {g h n p : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (G : AtTwo A B t n 3) (hp : ¬IsActive A B p)
    (ha2 : A 2 p≠0) (hbeta : beta B t p≠0) :
    ∀i,i≠2→A i p=0 := by
  obtain ⟨i,hi⟩:=(minimum_bilateral A B hM).2 p
  have h2 : B p 2=0 := (mul_eq_zero.mp (no_active_prod A B hp 2)).resolve_left ha2
  have hAi : A i p=0 := (mul_eq_zero.mp (no_active_prod A B hp i)).resolve_right hi
  fin_cases i
  · have he : pairTerm (B*A) g p≠0 := (E.pair_ne_iff hp).mpr
      ⟨by change A 0 p=0 at hAi; rw [hAi,zero_sub]; exact neg_ne_zero.mpr ha2,hbeta⟩
    exact (E.partner_pure_if_row_center hM he hi).dPure
  · have he : pairTerm (B*A) h p≠0 := (F.pair_ne_iff hp).mpr
      ⟨by change A 1 p=0 at hAi; rw [hAi,zero_sub]; exact neg_ne_zero.mpr ha2,hbeta⟩
    exact (F.partner_pure_if_row_center hM he hi).dPure
  · exact False.elim (hi h2)
  · have he : pairTerm (B*A) n p≠0 := (G.pair_ne_iff hp).mpr
      ⟨by change A 3 p=0 at hAi; rw [hAi,zero_sub]; exact neg_ne_zero.mpr ha2,hbeta⟩
    exact (G.partner_pure_if_row_center hM he hi).dPure

theorem no_three_same (hM : MinimumFailure A B) {t : K} (ht : t≠0)
    {g h n : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1)
    (G : AtTwo A B t n 3) : False := by
  have hpoint (p : J) :
      G.c*G.r*pairTerm (B*A) g p=E.c*E.r*pairTerm (B*A) n p := by
    by_cases hT : pairTerm (B*A) g p=0
    · by_cases hT' : pairTerm (B*A) n p=0
      · simp [hT,hT']
      · have hin:=G.partner_inactive hM hT'
        have h3:=G.partner_col_center_zero hM hT'
        obtain ⟨ha,hb⟩:=(G.pair_ne_iff hin).mp hT'
        have ha2 : A 2 p≠0:=by simpa [h3] using ha
        have H:=three_common_pure hM E F G hin ha2 hb
        rw [E.pair_formula hin,G.pair_formula hin,H 0 (by decide),H 3 (by decide)]
        ring
    · have hin:=E.partner_inactive hM hT
      have h0:=E.partner_col_center_zero hM hT
      obtain ⟨ha,hb⟩:=(E.pair_ne_iff hin).mp hT
      have ha2 : A 2 p≠0:=by simpa [h0] using ha
      have H:=three_common_pure hM E F G hin ha2 hb
      rw [E.pair_formula hin,G.pair_formula hin,H 0 (by decide),H 3 (by decide)]
      ring
  have hsum : G.c*G.r*(∑p,pairTerm (B*A) g p)=
      E.c*E.r*(∑p,pairTerm (B*A) n p) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _=>hpoint p)
  rw [gram_pairTerm_sum A B hM.1 g,gram_pairTerm_sum A B hM.1 n,E.trace,G.trace] at hsum
  simp [vc] at hsum
  have he : (3:K)*G.c*G.r*E.c*E.r*t=0 := by linear_combination -hsum
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (SafeCharFour.three_ne (K:=K)) G.cn) G.rn) E.cn) E.rn) ht he

theorem choose_dup (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t≠0) (ht1 : t≠1) (hz : ∀k,P.z k=zc t k)
    {g h : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1) :
    ∃n,Nonempty (AtDup A B t n 3) := by
  obtain ⟨n,hn⟩:=centered_exists A B hM.1 P.n1 3
  obtain ⟨i,j,c,hi,hij,hc,ha⟩:=P.column_shape n (hn.active A B)
  have hi3 : i=3 := (hi.2 3 hn.1).symm
  subst i
  have hsum:=P.row_sum n (hn.active A B)
  rw [Fin.sum_univ_four] at hsum
  have hsum' : sumRow B n=0:=hsum
  fin_cases j
  · exact ⟨n,⟨⟨c,hc,hn,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩⟩
  · exact ⟨n,⟨⟨c,hc,hn,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩⟩
  · obtain ⟨G⟩:=atTwo_of_column P ht1 hz hn (by decide) hc ha
    exact False.elim (no_three_same hM ht E F G)
  · exact False.elim (hij rfl)

end
end SafeSerialFour.FinalRanks.DoubleSame

#print axioms SafeSerialFour.FinalRanks.DoubleSame.choose_three
#print axioms SafeSerialFour.FinalRanks.DoubleSame.choose_dup
