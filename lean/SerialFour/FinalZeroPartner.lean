import SerialFour.CharThreeScalar
import SerialFour.FinalZeroInactive

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalRanks
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- All three inactive atom directions arise from the identity column
zero. Different linear tests isolate the three classes, so no
assumption on their aggregate coefficients is necessary. -/
theorem zero_model_directions [CharP K 3] (hMin : MinimumFailure A B) (Z : ZeroModel A B)
    {g0 g1 g2 g3 : J} (h0 : ZC0 A B g0) (h1 : ZC1 A B g1) (h2 : ZC2 A B g2) (h3 : ZC3 A B g3) :
    (∃ d,ZD0 A B d)∧(∃ d,ZD1 A B d)∧(∃ d,ZD2 A B d) := by
  have hAct (d : J) (hd : IsActive A B d) (hb : B d 0≠0) : ZC0 A B d := by
    obtain ⟨a,ha,hs⟩ := Z.col_shape d hd
    have hA0 : A 0 d≠0 := by rcases hs with hs|hs <;> rwa [hs.1]
    obtain ⟨i,hi⟩ := Z.N1 d hd
    have he : (0:Fin 4)=i := hi.2 0 (mul_ne_zero hA0 hb)
    exact zero_center0 A B hMin Z (he.symm ▸ hi)
  have hs (i : Fin 4) : (∑ d : J,A i d*B d 0)=(1:Matrix (Fin 4) (Fin 4) K) i 0 := by
    rw [←hMin.1]
    rfl
  have hSum0 : ∑ d : J,(A 3 d-A 0 d)*B d 0= -1 := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,hs]
    norm_num [Matrix.one_apply]
  have hSum1 : ∑ d : J,(A 1 d+A 3 d-A 0 d)*B d 0= -1 := by
    simp_rw [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs]
    norm_num [Matrix.one_apply]
  have hSum2 : ∑ d : J,(A 2 d+A 3 d-A 0 d)*B d 0= -1 := by
    simp_rw [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs]
    norm_num [Matrix.one_apply]
  obtain ⟨d0,hd0⟩ : ∃ d : J,(A 3 d-A 0 d)*B d 0≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at hSum0
    exact neg_ne_zero.mpr one_ne_zero hSum0.symm
  obtain ⟨d1,hd1⟩ : ∃ d : J,(A 1 d+A 3 d-A 0 d)*B d 0≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at hSum1
    exact neg_ne_zero.mpr one_ne_zero hSum1.symm
  obtain ⟨d2,hd2⟩ : ∃ d : J,(A 2 d+A 3 d-A 0 d)*B d 0≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at hSum2
    exact neg_ne_zero.mpr one_ne_zero hSum2.symm
  have hI0 : Inactive A B d0 := by
    apply inactive_of_not_active A B
    intro he
    have h := hAct d0 he (mul_ne_zero_iff.mp hd0).2
    exact hd0 (by simp [h.a3])
  have hI1 : Inactive A B d1 := by
    apply inactive_of_not_active A B
    intro he
    have h := hAct d1 he (mul_ne_zero_iff.mp hd1).2
    exact hd1 (by simp [h.a1,h.a3])
  have hI2 : Inactive A B d2 := by
    apply inactive_of_not_active A B
    intro he
    have h := hAct d2 he (mul_ne_zero_iff.mp hd2).2
    exact hd2 (by simp [h.a2,h.a3])
  refine ⟨⟨d0,?_⟩,⟨d1,?_⟩,⟨d2,?_⟩⟩
  · rcases zero_inactive_class A B hMin h0 h1 h2 h3 hI0 (mul_ne_zero_iff.mp hd0).2 with h|h|h
    · exact h
    · exact False.elim (hd0 (by simp [h.a0,h.a3]))
    · exact False.elim (hd0 (by simp [h.a0,h.a3]))
  · rcases zero_inactive_class A B hMin h0 h1 h2 h3 hI1 (mul_ne_zero_iff.mp hd1).2 with h|h|h
    · exact False.elim (hd1 (by simp [h.a0,h.a3]))
    · exact h
    · exact False.elim (hd1 (by simp [h.a0,h.a1,h.a3]))
  · rcases zero_inactive_class A B hMin h0 h1 h2 h3 hI2 (mul_ne_zero_iff.mp hd2).2 with h|h|h
    · exact False.elim (hd2 (by simp [h.a0,h.a2,h.a3]))
    · exact False.elim (hd2 (by simp [h.a0,h.a2,h.a3]))
    · exact h

/-- Reachable partner of the center-zero donor has row pure at three
and nonzero column entries on all three other coordinates. -/
theorem zero_reachable_partner [CharP K 3] (hMin : MinimumFailure A B)
    {g d : J} (hg : ZC0 A B g) (hT : pairTerm (B*A) g d≠0)
    (hR : ∃ i j,(framePair A B g d).Reach i j) :
    B d 0=0∧B d 1=0∧B d 2=0∧B d 3≠0∧A 3 d=0∧A 1 d≠0 := by
  have hNo := minimum_noFlag A B hMin
  have hdI : ¬IsActive A B d := fun ha=>hT (senior_pair_zero_of_noFlag A B hMin.1 hNo (hg.center.active A B) ha)
  have hA (i : Fin 4) (hi : A i g≠0) : i=0∨i=3 := by fin_cases i <;> simp_all [hg.a1,hg.a2]
  have hB (i : Fin 4) (hi : B g i=0) : i=3 := by fin_cases i <;> simp_all [hg.b0,hg.b1,hg.b2]
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT hR
  let C := (framePair A B g d).rowPerm σ
  change C.OrderedSupport∨C.swapLabels.OrderedSupport∨C.swapFactors.OrderedSupport∨C.swapFactors.swapLabels.OrderedSupport at hσ
  have hOther : C.swapFactors.OrderedSupport := by
    rcases hσ with hs|hs|hs|hs
    · obtain ⟨ha0,_,ha2,ha3,_⟩ := hs
      have h0 := hA (σ 0) ha0
      have h2 := hA (σ 2) ha2
      have h3 := hA (σ 3) ha3
      have h02 := σ.injective.ne (show (0:Fin 4)≠2 by decide)
      have h03 := σ.injective.ne (show (0:Fin 4)≠3 by decide)
      have h23 := σ.injective.ne (show (2:Fin 4)≠3 by decide)
      omega
    · exact False.elim (hdI ⟨σ 0,hs.1,hs.2.2.2.2.1⟩)
    · exact hs
    · exact False.elim (hdI ⟨σ 0,hs.2.2.2.2.1,hs.1⟩)
  obtain ⟨_,hb1,_,_,_,_,_,_,hc0,hc1,hc2,hc3,hd0,hd1,hd2,hd3,_⟩ := hOther
  have he1 : σ 1=3 := hB (σ 1) hb1
  have hbzero (i : Fin 4) (hi : i≠3) : B d i=0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact hc0
    · exact False.elim (hi he1)
    · exact hc2
    · exact hc3
  have ha_ne (i : Fin 4) (hi : i≠3) : A i d≠0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j
    · exact hd0
    · exact False.elim (hi he1)
    · exact hd2
    · exact hd3
  exact ⟨hbzero 0 (by decide),hbzero 1 (by decide),hbzero 2 (by decide),he1 ▸ hc1,he1 ▸ hd1,ha_ne 1 (by decide)⟩

structure ZPartner (d : J) : Prop where
  a3 : A 3 d=0
  b0 : B d 0=0
  b1 : B d 1=0
  b2 : B d 2=0
  b3 : B d 3≠0
  diff : A 1 d≠A 2 d

theorem zero_partner_exists [CharP K 3] (hMin : MinimumFailure A B)
    (hPartner : ∀ g : J,(B*A) g g≠0→∃ d : J,pairTerm (B*A) g d≠0)
    {g0 g1 g2 g3 : J} (h0 : ZC0 A B g0) (h1 : ZC1 A B g1) (h2 : ZC2 A B g2) (h3 : ZC3 A B g3) :
    ∃ d,ZPartner A B d := by
  obtain ⟨d,hT⟩ := hPartner g0 (centered_trace_ne A B h0.center)
  have hdI : Inactive A B d := inactive_of_not_active A B
    (fun ha=>hT (senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) (h0.center.active A B) ha))
  have hCross : (B*A) g0 d*(B*A) d g0≠0 := by
    unfold pairTerm at hT
    rw [inactive_trace A B hdI,mul_zero,zero_sub,neg_ne_zero] at hT
    exact hT
  by_cases hr : ∃ i j,(framePair A B g0 d).Reach i j
  · obtain ⟨hb0,hb1,hb2,hb3,ha3,ha1⟩ := zero_reachable_partner A B hMin h0 hT hr
    have hT3 := h3.Tzero A B hMin hb3
    have he := inactive_T_product_zero A B hdI hT3
    rw [h3.cross1 A B,h3.cross2 A B,ha3,hb0,mul_zero,add_zero,zero_add] at he
    have hz := (mul_eq_zero.mp he).resolve_right (mul_ne_zero h3.a3 hb3)
    refine ⟨d,⟨ha3,hb0,hb1,hb2,hb3,?_⟩⟩
    intro hh
    rw [←hh] at hz
    apply mul_ne_zero h3.b3 ha1
    linear_combination hz-A 1 d*h3.bsum
  · push_neg at hr
    have hT' : (framePair A B g0 d).gramDet≠0 := by rw [framePair_gram]; exact hT
    obtain ⟨heA,heB⟩ := PairData.crossing_zero_of_active_of_noReach hr hT'
      (Or.inl h0.center.1 : (framePair A B g0 d).Active 0)
    have hb0 : B d 0=0 := (mul_eq_zero.mp heA).resolve_left h0.a0
    have ha0 : A 0 d=0 := (mul_eq_zero.mp heB).resolve_right h0.b0
    rw [h0.cross1 A B,h0.cross2 A B,ha0,hb0,mul_zero,zero_add] at hCross
    obtain ⟨hc1,hc2⟩ := mul_ne_zero_iff.mp hCross
    have hDiff := sub_ne_zero.mp (mul_ne_zero_iff.mp hc1).2
    have hb3 : B d 3≠0 := by simpa only [zero_add] using (mul_ne_zero_iff.mp hc2).2
    have ha3 := (mul_eq_zero.mp (hdI 3)).resolve_right hb3
    by_cases ha1 : A 1 d=0
    · have ha2 : A 2 d≠0 := by intro he; exact hDiff (ha1.trans he.symm)
      have hb2 := (mul_eq_zero.mp (hdI 2)).resolve_left ha2
      have hh := inactive_T_product_zero A B hdI (h2.Tzero A B hMin ha2)
      rw [h2.cross1 A B,h2.cross2 A B,ha3,hb0,hb2,add_zero,zero_add,add_zero] at hh
      have hb1 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2.b2 ha2))).resolve_left h2.a2
      exact ⟨d,⟨ha3,hb0,hb1,hb2,hb3,hDiff⟩⟩
    · have hb1 := (mul_eq_zero.mp (hdI 1)).resolve_left ha1
      have hh := inactive_T_product_zero A B hdI (h1.Tzero A B hMin ha1)
      rw [h1.cross1 A B,h1.cross2 A B,ha3,hb0,hb1,add_zero,zero_add,zero_add] at hh
      have hb2 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h1.b1 ha1))).resolve_left h1.a1
      exact ⟨d,⟨ha3,hb0,hb1,hb2,hb3,hDiff⟩⟩

#print axioms zero_model_directions
#print axioms zero_partner_exists
end SerialFour.FinalRanks
