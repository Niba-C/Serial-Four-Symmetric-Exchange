import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33KindSTrace
import SerialFour.PairStrong

open Matrix
open scoped BigOperators Matrix

namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem typeS_A_support {a : J}
    (ha : TypeSTraced A B a) (i : Fin 4) (hi : A i a≠0) :
    i=1 ∨ i=2 := by
  fin_cases i <;> simp_all [ha.a0,ha.a3]

theorem typeS_B_zero {a : J}
    (ha : TypeSTraced A B a) (i : Fin 4) (hi : B a i=0) : i=1 := by
  fin_cases i <;> simp_all [ha.b0,ha.b2,ha.b3]

/-- The final reachable-branch shape: the nonzero Gram partner of the
centered L N1 atom, if reached, must have a pure B factor at k and A
nonzero on all three other rows. The other three senior template
orientations are explicitly excluded. -/
theorem typeS_reachable_partner_shape [CharP K 3]
    (hMin : MinimumFailure A B)
    {a e : J} (ha : TypeSTraced A B a)
    (hT : pairTerm (B*A) a e ≠ 0)
    (hReach : ∃ i j, (framePair A B a e).Reach i j) :
    B e 1 ≠ 0 ∧ A 1 e = 0 ∧
    (∀ i ≠ (1:Fin 4), B e i = 0) ∧
    (∀ i ≠ (1:Fin 4), A i e ≠ 0) := by
  have hNo := minimum_noFlag A B hMin
  have hActA : IsActive A B a := ⟨2,by rw [ha.a2]; exact ha.a1,by rw [ha.b2]; exact neg_ne_zero.mpr ha.b0⟩
  have heInactive : ¬IsActive A B e := fun he =>
    hT (senior_pair_zero_of_noFlag A B hMin.1 hNo hActA he)
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT hReach
  let C := (framePair A B a e).rowPerm σ
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
    C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport at hσ
  have hfirst : ¬ C.OrderedSupport := by
    intro hs
    obtain ⟨ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3,hc0,hc1,hc2,hc3,hd0,hd1,hd2,hd3,_⟩ := hs
    have h0 : σ 0=1 ∨ σ 0=2 := typeS_A_support A B ha (σ 0) ha0
    have h2 : σ 2=1 ∨ σ 2=2 := typeS_A_support A B ha (σ 2) ha2
    have h3 : σ 3=1 ∨ σ 3=2 := typeS_A_support A B ha (σ 3) ha3
    have h02 := σ.injective.ne (show (0:Fin 4)≠2 by decide)
    have h03 := σ.injective.ne (show (0:Fin 4)≠3 by decide)
    have h23 := σ.injective.ne (show (2:Fin 4)≠3 by decide)
    omega
  have hsecond : ¬ C.swapLabels.OrderedSupport := by
    intro hs
    exact heInactive ⟨σ 0,hs.1,hs.2.2.2.2.1⟩
  have hfourth : ¬ C.swapFactors.swapLabels.OrderedSupport := by
    intro hs
    exact heInactive ⟨σ 0,hs.2.2.2.2.1,hs.1⟩
  have hs : C.swapFactors.OrderedSupport := by
    rcases hσ with hs|hs|hs|hs
    · exact False.elim (hfirst hs)
    · exact False.elim (hsecond hs)
    · exact hs
    · exact False.elim (hfourth hs)
  obtain ⟨ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3,hc0,hc1,hc2,hc3,hd0,hd1,hd2,hd3,_⟩ := hs
  have hσ1 : σ 1 = 1 := typeS_B_zero A B ha (σ 1) ha1
  have hB2 : B e 1 ≠ 0 := by
    have hh : B e (σ 1) ≠ 0 := hc1
    rwa [hσ1] at hh
  have hA2 : A 1 e = 0 := by
    have hh : A (σ 1) e = 0 := hd1
    rwa [hσ1] at hh
  refine ⟨hB2,hA2,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact hc0
    · exact False.elim (hi hσ1)
    · exact hc2
    · exact hc3
  · intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact hd0
    · exact False.elim (hi hσ1)
    · exact hd2
    · exact hd3


theorem typeS_reach_partner_contra [CharP K 3] (hMin : MinimumFailure A B)
    {g a e : J} {γ : K} (h : Shape A B g γ) (ha : TypeSTraced A B a)
    (hProp : ∀ d, IsL A d → Z B d=0 ∧ W B d*u A d=0)
    (hT : pairTerm (B*A) a e≠0)
    (hReach : ∃ i j,(framePair A B a e).Reach i j) : False := by
  obtain ⟨heB1,heA1,heB,heA⟩ := typeS_reachable_partner_shape A B hMin ha hT hReach
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have heR : IsR B e := by simp [IsR,X,heB 0 (by decide),heB 2 (by decide),heB1]
  have hey := (L_R_disjoint A B h hgPair e).resolve_right heR
  have heS : TypeS A B e := ⟨heA 0 (by decide),heA1,by
      unfold y at hey
      rw [heA1,sub_zero] at hey
      linear_combination hey,
    heB 0 (by decide),heB1,heB 2 (by decide),heB 3 (by decide)⟩
  have haL : IsL A a := by simp [IsL,y,ha.a0,ha.a1,ha.a3]
  have hga : (B*A) g a≠0 := by rw [forward_cross A B h]; exact mul_ne_zero h.gamma_ne haL
  have heg : (B*A) e g≠0 := by rw [backward_cross A B h]; exact heR
  have hae : (B*A) a e≠0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,ha.b1,ha.b2,ha.b3,heS.a3]
    simp only [zero_mul,zero_add,add_zero]
    intro he
    apply mul_ne_zero (neg_ne_zero.mpr ha.b0) (heA 2 (by decide))
    linear_combination he
  have hag : (B*A) a g=0 := by
    have hp := hgPair a
    unfold pairTerm at hp
    rw [shape_trace A B h,zero_mul,zero_sub,neg_eq_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hga
  have hge : (B*A) g e=0 := by rw [forward_cross A B h,hey,mul_zero]
  have h3 : tripleTerm (B*A) g a e≠0 := by
    unfold tripleTerm
    rw [shape_trace A B h,hag,hge]
    simp only [zero_mul,mul_zero,zero_sub,sub_zero,zero_add,add_zero]
    exact mul_ne_zero (mul_ne_zero hga hae) heg
  obtain ⟨d,hFull⟩ := tripleEndpoint_exists A B hMin.1 h3
  obtain ⟨E⟩ := pairedFull_first_third hFull
  exact (heA 2 (by decide)) (typeS_properties A B h heS hMin.1 (minimum_noFlag A B hMin) E).1

theorem typeS_nonreach_partner_contra [CharP K 3] (hMin : MinimumFailure A B)
    {g a e : J} {γ : K} (h : Shape A B g γ) (ha : TypeSTraced A B a)
    (hProp : ∀ d, IsL A d → Z B d=0 ∧ W B d*u A d=0)
    (hT : pairTerm (B*A) a e≠0)
    (hNoReach : ∀ i j,¬(framePair A B a e).Reach i j) : False := by
  have hNo := minimum_noFlag A B hMin
  have haA2 : A 2 a≠0 := by rw [ha.a2]; exact ha.a1
  have haB2 : B a 2≠0 := by rw [ha.b2]; exact neg_ne_zero.mpr ha.b0
  have heI : ∀ i,A i e*B e i=0 := by
    intro i
    by_contra hn
    exact hT (senior_pair_zero_of_noFlag A B hMin.1 hNo ⟨2,haA2,haB2⟩
      ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩)
  have heTrace : (B*A) e e=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm]
    exact heI i
  have ht' : (framePair A B a e).gramDet≠0 := by rw [framePair_gram]; exact hT
  obtain ⟨hrR,hrS⟩ := PairData.crossing_zero_of_active_of_noReach hNoReach ht' (Or.inl (mul_ne_zero haA2 haB2) : (framePair A B a e).Active 2)
  have heB2 : B e 2=0 := (mul_eq_zero.mp hrR).resolve_left haA2
  have heA2 : A 2 e=0 := (mul_eq_zero.mp hrS).resolve_right haB2
  unfold pairTerm at hT
  rw [heTrace,mul_zero,zero_sub,neg_ne_zero] at hT
  obtain ⟨hae,hea⟩ := mul_ne_zero_iff.mp hT
  have heB1 : B e 1≠0 := by
    intro he
    exact hea (by simp [Matrix.mul_apply,Fin.sum_univ_four,ha.a0,ha.a3,heB2,he])
  have heA1 := (mul_eq_zero.mp (heI 1)).resolve_right heB1
  have heL : IsL A e := by
    intro he
    unfold y at he
    rw [heA1,sub_zero] at he
    apply hae
    rw [Matrix.mul_apply,Fin.sum_univ_four,ha.b1,ha.b2,ha.b3,heA2]
    simp only [zero_mul,mul_zero,zero_add,add_zero]
    linear_combination B a 0*he
  obtain ⟨heZ,_⟩ := hProp e heL
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have heX := (L_R_disjoint A B h hgPair e).resolve_left heL
  have heB0 : B e 0≠0 := by
    intro hz
    unfold X at heX
    rw [heB2,hz,zero_add,add_zero] at heX
    exact heB1 heX
  have heB3 : B e 3≠0 := by rw [sub_eq_zero.mp heZ]; exact heB0
  have heA0 := (mul_eq_zero.mp (heI 0)).resolve_right heB0
  have heA3 := (mul_eq_zero.mp (heI 3)).resolve_right heB3
  exact heL (by simp [y,heA0,heA1,heA3])

theorem typeS_not_viable [CharP K 3] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : TypeS A B q)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (E : PairEndpoint A B g q) : False := by
  have hProp := (typeS_properties A B h hq hMin.1 (minimum_noFlag A B hMin) E).2
  obtain ⟨a,ha⟩ := exists_typeS_traced A B hMin h hSource hProp
  obtain ⟨e,_,hT⟩ := minimum_nonzero_trace_partner_charThree A B hMin a ha.trace_ne
  by_cases hr : ∃ i j,(framePair A B a e).Reach i j
  · exact typeS_reach_partner_contra A B hMin h ha hProp hT hr
  · push_neg at hr
    exact typeS_nonreach_partner_contra A B hMin h ha hProp hT hr

#print axioms typeS_reachable_partner_shape
#print axioms typeS_not_viable

end SerialFour.Source33
