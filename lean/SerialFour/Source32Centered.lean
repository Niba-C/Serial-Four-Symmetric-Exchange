import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source32NoN

open Matrix
namespace SerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Explicit no-dense hypothesis for active trace-zero atoms, to be
discharged by the actual preceding O support theorem. -/
def ONoDense : Prop :=
  ∀ d, (B*A) d d = 0 → (∃ i,A i d * B d i ≠ 0) →
    (∃ i,A i d = 0) ∧ (∃ i,B d i = 0)

structure ActiveK_O (d : J) : Prop where
  traceZero : (B*A) d d = 0
  neutral : IsNeutral A B d
  a0 : A 0 d = 0
  a1 : A 1 d = 0
  a2 : A 2 d ≠ 0
  a3 : A 3 d ≠ 0
  b2 : B d 2 ≠ 0
  b3 : B d 3 ≠ 0
  choice : (B d 0 = -B d 2 ∧ B d 1 = 0) ∨ (B d 1 = -B d 2 ∧ B d 0 = 0)

/-- Actual O donor active on the A-only extra k of g. Existence follows
from ABkk=1; no N donor is active there. We need only one such O atom,
not the stronger uniqueness or ratio statement from the exploratory
ordinary proof. -/
theorem exists_activeK_O [CharP K 3]
    (hMin : MinimumFailure A B) (hSparse : ONoDense A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e, (∃ i,A i e*B e i≠0) → (B*A) e g = 0)
    (hProp : SourceProperties A B) : ∃ d : J, ActiveK_O A B d := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 2 2) hMin.1
  change (∑ d : J, A 2 d * B d 2) = 1 at he
  obtain ⟨d,hd⟩ : ∃ d : J,A 2 d*B d 2≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at he
    exact one_ne_zero he.symm
  obtain ⟨hdA2,hdB2⟩ := mul_ne_zero_iff.mp hd
  have ht := no_N_active_k A B hMin h hSource hProp d hd
  have hdPair := minimum_zero_trace_active_all_pair_zero A B hMin d ht ⟨2,hd⟩
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hdX : X B d = 0 := by
    by_contra hn
    exact hd (R_inactive A B h hSource hn 2)
  have hdy : y A d = 0 := by
    by_contra hn
    exact hdB2 (hProp.L_B2_zero d hn)
  have hEq : A 1 d = A 0 d := (sub_eq_zero.mp hdy).symm
  have hdA0 : A 0 d = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := (hSparse d ht ⟨2,hd⟩).1
    have hdA3 : A 3 d = 0 := by
      fin_cases i <;> simp_all
    have hdu : u A d = 0 := by
      rw [adapted_gram A B,hdX,hdy,show v A d = 0 from hdA3] at ht
      simp only [zero_mul,mul_zero,zero_add,add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left hdB2
    obtain ⟨q,hq⟩ := reconstruct_exists A B h hMin.1 hgPair hSource
    have hq3 := hProp.reconstruct_missing q hq
    have hqy : y A q = 0 := by simp [y,hq.a1]
    have hqu : u A q ≠ 0 := by simp [u,hq.a1,hq.a2,hq.a0]
    have hqX : X B q ≠ 0 := by simp [X,hq.b0,hq.b1,hq.b2]
    have hdq : (B*A) d q ≠ 0 := by
      rw [adapted_gram A B,hdX,hqy,show v A q=0 from hq3]
      simp [W,hdB2,hqu]
    have hqd : (B*A) q d ≠ 0 := by
      rw [adapted_gram A B,hdy,hdu,show v A d=0 from hdA3]
      simp [x,hEq,hn,hqX]
    have hp := hdPair q
    unfold pairTerm at hp
    rw [ht,zero_mul,zero_sub,neg_eq_zero] at hp
    exact mul_ne_zero hdq hqd hp
  have hdA1 := hEq.trans hdA0
  have hzsum : ∑ i : Fin 4,A i d*B d i = 0 := by
    have hh : ∑ i : Fin 4,A i d*B d i = (B*A) d d := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact hh.trans ht
  rw [Fin.sum_univ_four,hdA0,hdA1] at hzsum
  simp only [zero_mul,zero_add] at hzsum
  have hdAct3 : A 3 d*B d 3 ≠ 0 := by
    intro hz
    rw [hz,add_zero] at hzsum
    exact hd hzsum
  obtain ⟨hdA3,hdB3⟩ := mul_ne_zero_iff.mp hdAct3
  obtain ⟨i,hi⟩ := (hSparse d ht ⟨2,hd⟩).2
  have hchoice : (B d 0 = -B d 2 ∧ B d 1 = 0) ∨ (B d 1 = -B d 2 ∧ B d 0 = 0) := by
    unfold X at hdX
    fin_cases i
    · right
      constructor
      · change B d 0 = 0 at hi
        rw [hi,zero_add] at hdX
        linear_combination hdX
      · exact hi
    · left
      constructor
      · change B d 1 = 0 at hi
        rw [hi,add_zero] at hdX
        linear_combination hdX
      · exact hi
    · exact False.elim (hdB2 hi)
    · exact False.elim (hdB3 hi)
  exact ⟨d,⟨ht,⟨hdy,hdX⟩,hdA0,hdA1,hdA2,hdA3,hdB2,hdB3,hchoice⟩⟩

/-- If an L traced atom were active on both S rows, its N2 opposite
partner would violate the all-pair determinant vanishing of the chosen
O atom active at rows 2 and 3. -/
theorem L_not_both_S_active [CharP K 3] (hMin : MinimumFailure A B)
    {g d a : J} {γ : K} (h : Shape A B g γ) (hd : ActiveK_O A B d)
    (hProp : SourceProperties A B) (haL : IsL A a) (haN : (B*A) a a ≠ 0)
    (haB3 : B a 3 ≠ 0) :
    ¬(A 0 a * B a 0 ≠ 0 ∧ A 1 a * B a 1 ≠ 0) := by
  rintro ⟨ha0,ha1⟩
  have hdPair := minimum_zero_trace_active_all_pair_zero A B hMin d hd.traceZero
    ⟨2,mul_ne_zero hd.a2 hd.b2⟩
  obtain ⟨p,_,hp,_,_,_⟩ :=
    minimum_nonzero_trace_multiply_active_shape A B hMin a haN (r:=0) (s:=1)
      (by decide) ha0 ha1
  obtain ⟨i,j,hij,hi0,hi1,hj0,hj1,hiA,hiB,hjA,hjB,hpA,hpB,hpAz,hpBz,hall⟩ := hp.witness
  have haA3 := hProp.L_B3_A3_zero a haL haB3
  have hi2 : i = 2 := by
    fin_cases i <;> simp_all
  have hj3 : j = 3 := by
    fin_cases j <;> simp_all
  subst i
  subst j
  have hpd : (B*A) p d ≠ 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hpBz 0 (by decide),hpBz 1 (by decide),
      hpBz 3 (by decide)]
    simp [mul_ne_zero hpB hd.a2]
  have hdp : (B*A) d p ≠ 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hpAz 0 (by decide),hpAz 1 (by decide),
      hpAz 2 (by decide)]
    simp [mul_ne_zero hd.b3 hpA]
  have hp0 := hdPair p
  unfold pairTerm at hp0
  rw [hd.traceZero,zero_mul,zero_sub,neg_eq_zero] at hp0
  exact mul_ne_zero hdp hpd hp0

/-- Exact support of one traced L label, centered on one of the two S
rows, with its A-only extra at row 2 and two B-only extras. -/
structure CenteredL (a : J) (r s : Fin 4) : Prop where
  center : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)
  trace_ne : (B*A) a a ≠ 0
  A_r : A r a ≠ 0
  A_s : A s a = 0
  A_2 : A 2 a = A r a
  A_3 : A 3 a = 0
  B_r : B a r ≠ 0
  B_s : B a s = -B a r
  B_2 : B a 2 = 0
  B_3 : B a 3 ≠ 0

/-- A single one of the two S choices of the O donor suffices to force a
traced L label to be centered on that row. No coalescing of all L atoms
or normalization of their total trace is needed. -/
theorem exists_centered_L [CharP K 3] (hMin : MinimumFailure A B)
    {g d : J} {γ : K} (h : Shape A B g γ)
    (hd : ActiveK_O A B d)
    (hSource : ∀ e, (∃ i,A i e*B e i≠0) → (B*A) e g = 0)
    (hProp : SourceProperties A B)
    (hNeutral : ∃ b : J,IsNeutral A B b ∧ (B*A) b b≠0) :
    ∃ a : J, ∃ r s : Fin 4, CenteredL A B a r s := by
  have hNN := minimum_trace_pair_zero A B hMin
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hdPair := minimum_zero_trace_active_all_pair_zero A B hMin d hd.traceZero
    ⟨2,mul_ne_zero hd.a2 hd.b2⟩
  obtain ⟨a,haL,haN⟩ := L_traced_exists A B h hMin.1 hgPair hProp
  obtain ⟨b,hbNeu,hbN⟩ := hNeutral
  have haB3 := (L_neutral_cross A B h hgPair hNN hProp haL haN hbNeu hbN).1
  have haA3 := hProp.L_B3_A3_zero a haL haB3
  have haB2 := hProp.L_B2_zero a haL
  have haY : B a 0 ≠ 0 := by
    rw [L_mass A B h hgPair hProp a haL] at haN
    exact (mul_ne_zero_iff.mp haN).2
  have haX := (L_R_disjoint A B h hgPair a).resolve_left haL
  have haB1 : B a 1 = -B a 0 := by
    unfold X at haX
    rw [haB2,add_zero] at haX
    linear_combination haX
  have haB1ne : B a 1 ≠ 0 := by rw [haB1]; exact neg_ne_zero.mpr haY
  have had : (B*A) a d ≠ 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hd.a0,hd.a1,haB2]
    simp [mul_ne_zero haB3 hd.a3]
  have hda : (B*A) d a = 0 := by
    have he := hdPair a
    unfold pairTerm at he
    rw [hd.traceZero,zero_mul,zero_sub,neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_right had
  have hnot := L_not_both_S_active A B hMin h hd hProp haL haN haB3
  rcases hd.choice with ⟨hdB0,hdB1⟩|⟨hdB1,hdB0⟩
  · have haA2 : A 2 a = A 0 a := by
      rw [Matrix.mul_apply,Fin.sum_univ_four,hdB0,hdB1,haA3] at hda
      simp only [zero_mul,mul_zero,zero_add,add_zero] at hda
      apply mul_left_cancel₀ hd.b2
      linear_combination hda
    have haA0 : A 0 a ≠ 0 := by
      intro hn
      have haA2z := haA2.trans hn
      have haAct1 : A 1 a ≠ 0 := by
        intro hz
        apply haN
        simp [Matrix.mul_apply,Fin.sum_univ_four,hn,hz,haA2z,haA3]
      obtain ⟨i,hi,hAi⟩ := (minimum_no_pure_active A B hMin haAct1 haB1ne).1
      fin_cases i <;> simp_all
    have haA1 : A 1 a = 0 := by
      by_contra hn
      exact hnot ⟨mul_ne_zero haA0 haY,mul_ne_zero hn haB1ne⟩
    exact ⟨a,0,1,⟨Or.inl ⟨rfl,rfl⟩,haN,haA0,haA1,haA2,haA3,haY,haB1,haB2,haB3⟩⟩
  · have haA2 : A 2 a = A 1 a := by
      rw [Matrix.mul_apply,Fin.sum_univ_four,hdB0,hdB1,haA3] at hda
      simp only [zero_mul,mul_zero,zero_add,add_zero] at hda
      apply mul_left_cancel₀ hd.b2
      linear_combination hda
    have haA1 : A 1 a ≠ 0 := by
      intro hn
      have haA2z := haA2.trans hn
      have haAct0 : A 0 a ≠ 0 := by
        intro hz
        apply haN
        simp [Matrix.mul_apply,Fin.sum_univ_four,hn,hz,haA2z,haA3]
      obtain ⟨i,hi,hAi⟩ := (minimum_no_pure_active A B hMin haAct0 haY).1
      fin_cases i <;> simp_all
    have haA0 : A 0 a = 0 := by
      by_contra hn
      exact hnot ⟨mul_ne_zero hn haY,mul_ne_zero haA1 haB1ne⟩
    have hswap : B a 0 = -B a 1 := by linear_combination haB1
    exact ⟨a,1,0,⟨Or.inr ⟨rfl,rfl⟩,haN,haA1,haA0,haA2,haA3,haB1ne,hswap,haB2,haB3⟩⟩

#print axioms exists_activeK_O
#print axioms L_not_both_S_active
#print axioms exists_centered_L

end SerialFour.Source32
