import SerialFour.Source32Separator
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source32Centered
import SerialFour.PairStrong

open Matrix
open scoped BigOperators Matrix

namespace SerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem center_A_support {a : J} {r s : Fin 4}
    (ha : CenteredL A B a r s) (i : Fin 4) (hi : A i a ≠ 0) :
    i=r ∨ i=2 := by
  rcases ha.center with ⟨hr,hs⟩ | ⟨hr,hs⟩ <;> subst r <;> subst s <;>
    fin_cases i <;> simp_all [ha.A_s,ha.A_3]

theorem center_B_zero {a : J} {r s : Fin 4}
    (ha : CenteredL A B a r s) (i : Fin 4) (hi : B a i = 0) : i=2 := by
  have hsB : B a s ≠ 0 := by rw [ha.B_s]; exact neg_ne_zero.mpr ha.B_r
  rcases ha.center with ⟨hr,hs⟩ | ⟨hr,hs⟩ <;> subst r <;> subst s <;>
    fin_cases i <;> simp_all [ha.B_r,ha.B_3,hsB]

/-- The final reachable-branch shape: the nonzero Gram partner of the
centered L N1 atom, if reached, must have a pure B factor at k and A
nonzero on all three other rows. The other three senior template
orientations are explicitly excluded. -/
theorem centered_reachable_partner_shape [CharP K 3]
    (hMin : MinimumFailure A B)
    {a e : J} {r s : Fin 4} (ha : CenteredL A B a r s)
    (hT : pairTerm (B*A) a e ≠ 0)
    (hReach : ∃ i j, (framePair A B a e).Reach i j) :
    B e 2 ≠ 0 ∧ A 2 e = 0 ∧
    (∀ i ≠ (2:Fin 4), B e i = 0) ∧
    (∀ i ≠ (2:Fin 4), A i e ≠ 0) := by
  have hNo := minimum_noFlag A B hMin
  have hActA : IsActive A B a := ⟨r,ha.A_r,ha.B_r⟩
  have heInactive : ¬IsActive A B e := fun he =>
    hT (senior_pair_zero_of_noFlag A B hMin.1 hNo hActA he)
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT hReach
  let C := (framePair A B a e).rowPerm σ
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
    C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport at hσ
  have hfirst : ¬ C.OrderedSupport := by
    intro hs
    obtain ⟨ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3,hc0,hc1,hc2,hc3,hd0,hd1,hd2,hd3,_⟩ := hs
    have h0 : σ 0=r ∨ σ 0=2 := center_A_support A B ha (σ 0) ha0
    have h2 : σ 2=r ∨ σ 2=2 := center_A_support A B ha (σ 2) ha2
    have h3 : σ 3=r ∨ σ 3=2 := center_A_support A B ha (σ 3) ha3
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
  have hσ1 : σ 1 = 2 := center_B_zero A B ha (σ 1) ha1
  have hB2 : B e 2 ≠ 0 := by
    have hh : B e (σ 1) ≠ 0 := hc1
    rwa [hσ1] at hh
  have hA2 : A 2 e = 0 := by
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

theorem centered_reachable_contradiction [CharP K 3]
    (hMin : MinimumFailure A B)
    {g a e : J} {γ : K} (h : Shape A B g γ)
    {r s : Fin 4} (ha : CenteredL A B a r s)
    (hProp : SourceProperties A B)
    (hT : pairTerm (B*A) a e ≠ 0)
    (hReach : ∃ i j, (framePair A B a e).Reach i j) : False := by
  obtain ⟨heB2,heA2,heB,heA⟩ := centered_reachable_partner_shape A B hMin ha hT hReach
  have hPair := minimum_zero_trace_active_all_pair_zero A B hMin g
    (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have heR : IsR B e := by simp [IsR,X,heB 0 (by decide),heB 1 (by decide),heB2]
  have hey := (L_R_disjoint A B h hPair e).resolve_right heR
  have he0 := heA 0 (by decide)
  have he3 := heA 3 (by decide)
  have heq : Reconstruct A B e :=
    ⟨he0,(sub_eq_zero.mp hey).symm,heA2,heB 0 (by decide),heB 1 (by decide),heB2⟩
  exact he3 (hProp.reconstruct_missing e heq)

/-- Nonreachable partner contradiction. The two factors vanish at the
active center; then O_g forces the other S-column entry to vanish, and
O_d forces a contradiction on the two extra rows. -/
theorem centered_nonreach_contradiction [CharP K 3]
    (hMin : MinimumFailure A B)
    {g d a e : J} {γ : K} (h : Shape A B g γ)
    (hd : ActiveK_O A B d) {r s : Fin 4} (ha : CenteredL A B a r s)
    (hT : pairTerm (B*A) a e ≠ 0)
    (hNoReach : ∀ i j, ¬ (framePair A B a e).Reach i j) : False := by
  have hNo := minimum_noFlag A B hMin
  have hActA : IsActive A B a := ⟨r,ha.A_r,ha.B_r⟩
  have heI : ∀ i, A i e*B e i=0 := by
    intro i
    by_contra hn
    obtain ⟨hA,hB⟩ := mul_ne_zero_iff.mp hn
    exact hT (senior_pair_zero_of_noFlag A B hMin.1 hNo hActA ⟨i,hA,hB⟩)
  have heTrace : (B*A) e e=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm]
    exact heI i
  have hCross : (B*A) a e * (B*A) e a ≠ 0 := by
    unfold pairTerm at hT
    rw [heTrace,mul_zero,zero_sub,neg_ne_zero] at hT
    exact hT
  obtain ⟨hae,hea⟩ := mul_ne_zero_iff.mp hCross
  have ht' : (framePair A B a e).gramDet≠0 := by rw [framePair_gram]; exact hT
  have hact : (framePair A B a e).Active r := Or.inl (mul_ne_zero ha.A_r ha.B_r)
  obtain ⟨hrR,hrS⟩ := PairData.crossing_zero_of_active_of_noReach hNoReach ht' hact
  have heBr : B e r=0 := (mul_eq_zero.mp hrR).resolve_left ha.A_r
  have heAr : A r e=0 := (mul_eq_zero.mp hrS).resolve_right ha.B_r
  have heB2 : B e 2≠0 := by
    intro hz
    apply hea
    rw [Matrix.mul_apply,Fin.sum_univ_four]
    rcases ha.center with ⟨hr,hs⟩|⟨hr,hs⟩ <;> subst r <;> subst s <;>
      simp [heBr,ha.A_s,ha.A_3,hz]
  have heA2 := (mul_eq_zero.mp (heI 2)).resolve_right heB2
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g
    (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have heAs : A s e=0 := by
    by_contra hn
    have heBs := (mul_eq_zero.mp (heI s)).resolve_left hn
    have hge : (B*A) g e≠0 := by
      rw [forward_cross A B h]
      apply mul_ne_zero h.gamma_ne
      rcases ha.center with ⟨hr,hs⟩|⟨hr,hs⟩ <;> subst r <;> subst s <;>
        simp [y,heAr,hn]
    have heg : (B*A) e g≠0 := by
      rw [backward_cross A B h]
      rcases ha.center with ⟨hr,hs⟩|⟨hr,hs⟩ <;> subst r <;> subst s <;>
        simp [X,heBr,heBs,heB2]
    have hp := hgPair e
    unfold pairTerm at hp
    rw [shape_trace A B h,zero_mul,zero_sub,neg_eq_zero] at hp
    exact mul_ne_zero hge heg hp
  have heA0 : A 0 e=0 := by rcases ha.center with ⟨hr,hs⟩|⟨hr,hs⟩ <;> subst r <;> subst s <;> assumption
  have heA1 : A 1 e=0 := by rcases ha.center with ⟨hr,hs⟩|⟨hr,hs⟩ <;> subst r <;> subst s <;> assumption
  have heA3 : A 3 e≠0 := by
    intro hz
    exact hae (by simp [Matrix.mul_apply,Fin.sum_univ_four,heA0,heA1,heA2,hz])
  have heB3 := (mul_eq_zero.mp (heI 3)).resolve_left heA3
  have hdPair := minimum_zero_trace_active_all_pair_zero A B hMin d hd.traceZero
    ⟨2,mul_ne_zero hd.a2 hd.b2⟩
  have hde : (B*A) d e≠0 := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,heA0,heA1,heA2,hd.b3,heA3]
  have hed : (B*A) e d≠0 := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,hd.a0,hd.a1,heB3,heB2,hd.a2]
  have hp := hdPair e
  unfold pairTerm at hp
  rw [hd.traceZero,zero_mul,zero_sub,neg_eq_zero] at hp
  exact mul_ne_zero hde hed hp

/-- Complete normalized A3/B2 source branch, conditional only on the
prior no-dense-O theorem. All three-cycle/no-three-cycle, near-tight cut,
active extra-coordinate, and actual final nonzero-pair partner branches
are discharged by the preceding literal modules. -/
theorem minimum_shape32_not_source [CharP K 3]
    (hMin : MinimumFailure A B) (hSparse : ONoDense A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i,A i d*B d i≠0) → (B*A) d g=0) : False := by
  have hProp := minimum_source_properties A B hMin h hSource
  obtain ⟨d,hd⟩ := exists_activeK_O A B hMin hSparse h hSource hProp
  by_cases hNeutral : ∃ b : J,IsNeutral A B b ∧ (B*A) b b≠0
  · obtain ⟨a,r,s,ha⟩ := exists_centered_L A B hMin h hd hSource hProp hNeutral
    obtain ⟨e,_,hT⟩ := minimum_nonzero_trace_partner_charThree A B hMin a ha.trace_ne
    by_cases hR : ∃ i j,(framePair A B a e).Reach i j
    · exact centered_reachable_contradiction A B hMin h ha hProp hT hR
    · push_neg at hR
      exact centered_nonreach_contradiction A B hMin h hd ha hT hR
  · have hNoNeutral (b : J) (hb : IsNeutral A B b) : (B*A) b b=0 := by
      by_contra hne
      exact hNeutral ⟨b,hb,hne⟩
    have hPair := minimum_zero_trace_active_all_pair_zero A B hMin g
      (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
    obtain ⟨q,hq⟩ := reconstruct_exists A B h hMin.1 hPair hSource
    have hqA3 := hProp.reconstruct_missing q hq
    have hdq : (B*A) d q≠0 := by
      rw [Matrix.mul_apply,Fin.sum_univ_four,hq.a1,hq.a2,hqA3]
      have he := mul_ne_zero hd.b2 hq.a0
      rcases hd.choice with ⟨h0,h1⟩|⟨h1,h0⟩ <;> simp [h0,h1,he]
    have hdAct : ∃ i,A i d*B d i≠0 := ⟨2,mul_ne_zero hd.a2 hd.b2⟩
    have hq3 := reconstruct_B3_ne A B hProp hq hd.a2 hdq hd.traceZero
      (minimum_zero_trace_active_all_pair_zero A B hMin d hd.traceZero hdAct q)
    exact no_neutral_trace_separator A B h hMin.1 hPair hSource hProp hNoNeutral
      (fun b ht ha=>(hSparse b ht ha).1)
      (fun b ht ha=>minimum_zero_trace_active_all_pair_zero A B hMin b ht ha q)
      hq hq3

#print axioms centered_reachable_partner_shape
#print axioms centered_reachable_contradiction
#print axioms centered_nonreach_contradiction
#print axioms minimum_shape32_not_source

end SerialFour.Source32
