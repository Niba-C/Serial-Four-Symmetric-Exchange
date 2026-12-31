import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source33BadRWitness

open Matrix
namespace SafeSerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem badWitness_reach_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q d e : J} (hd : BadRWitness A B g q d) (hT : pairTerm (B*A) d e≠0)
    (hr : ∃ i j,(framePair A B d e).Reach i j) : False := by
  have hNo := minimum_noFlag A B hMin
  have heI : ¬IsActive A B e := fun ha=>hT (senior_pair_zero_of_noFlag A B hMin.1 hNo ⟨0,hd.a0,hd.b0⟩ ha)
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT hr
  let C := (framePair A B d e).rowPerm σ
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨ C.swapFactors.OrderedSupport ∨
    C.swapFactors.swapLabels.OrderedSupport at hσ
  have hA (i : Fin 4) (hi : A i d≠0) : i=0∨i=3 := by fin_cases i <;> simp_all [hd.a1,hd.a2]
  have hB (i : Fin 4) (hi : B d i≠0) : i=0∨i=2 := by fin_cases i <;> simp_all [hd.b1,hd.b3]
  have hneq02 := σ.injective.ne (show (0:Fin 4)≠2 by decide)
  have hneq03 := σ.injective.ne (show (0:Fin 4)≠3 by decide)
  have hneq23 := σ.injective.ne (show (2:Fin 4)≠3 by decide)
  rcases hσ with hh|hh|hh|hh
  · obtain ⟨ha0,_,ha2,ha3,_⟩ := hh
    have h0 := hA (σ 0) ha0
    have h2 := hA (σ 2) ha2
    have h3 := hA (σ 3) ha3
    omega
  · exact heI ⟨σ 0,hh.1,hh.2.2.2.2.1⟩
  · obtain ⟨hb0,_,hb2,hb3,_⟩ := hh
    have h0 := hB (σ 0) hb0
    have h2 := hB (σ 2) hb2
    have h3 := hB (σ 3) hb3
    omega
  · exact heI ⟨σ 0,hh.2.2.2.2.1,hh.1⟩

theorem badR_forces_R_Z_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q d : J} {γ : K} (h : Shape A B g γ)
    (hq : BadR A B q) (hd : BadRWitness A B g q d)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) :
    ∀ e,IsR B e → Z B e=0 := by
  intro e heR
  by_contra hz
  have heq : (B*A) e q≠0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hq.a1,hq.a2,hq.a3]
    simp only [mul_zero,zero_add,add_zero]
    intro he
    apply mul_ne_zero (neg_ne_zero.mpr hz) hq.a0
    unfold Z
    linear_combination he
  obtain ⟨a,b,hspan⟩ := hd.spanQ e heq
  have he0 : A 0 e=a+b*A 0 q := by simp [hspan,h.a0]
  have he1 : A 1 e=a := by simp [hspan,h.a1,hq.a1]
  have he2 : A 2 e=a := by simp [hspan,h.a2,hq.a2]
  have he3 : A 3 e= -(b*A 0 q) := by simp [hspan,h.a3,hq.a3]
  have ht := R_trace_zero A B h hSource heR
  have ha : a≠0 := by
    intro ha
    have he' : (B*A) e e=a*(B*A) e g+b*(B*A) e q := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hspan i]
      ring
    rw [ht,ha,zero_mul,zero_add] at he'
    have hb := (mul_eq_zero.mp he'.symm).resolve_right heq
    obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 e
    exact hi (by simp [hspan,ha,hb])
  have hI := R_inactive A B h hSource heR
  have hb1 := (mul_eq_zero.mp (hI 1)).resolve_left (by rwa [he1] : A 1 e≠0)
  have hb2 := (mul_eq_zero.mp (hI 2)).resolve_left (by rwa [he2] : A 2 e≠0)
  have hb0 : B e 0≠0 := by simpa [IsR,X,hb1,hb2] using heR
  have ha0 := (mul_eq_zero.mp (hI 0)).resolve_right hb0
  have ha3 : A 3 e=a := by rw [ha0] at he0; linear_combination he3+he0
  have hb3 := (mul_eq_zero.mp (hI 3)).resolve_left (by rwa [ha3] : A 3 e≠0)
  have hde : (B*A) d e≠0 := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,ha0,hd.b1,hd.b2,hd.b3,he2,ha,hd.b0]
  have hed : (B*A) e d≠0 := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,hd.a1,hd.a2,hb3,hb0,hd.a0]
  have hT : pairTerm (B*A) d e≠0 := by unfold pairTerm; rw [ht,mul_zero,zero_sub,neg_ne_zero]; exact mul_ne_zero hde hed
  by_cases hr : ∃ i j,(framePair A B d e).Reach i j
  · exact badWitness_reach_impossible A B hMin hd hT hr
  · push_neg at hr
    have hT' : (framePair A B d e).gramDet≠0 := by rw [framePair_gram]; exact hT
    have ha' : (framePair A B d e).Active 0 := Or.inl (mul_ne_zero hd.a0 hd.b0)
    have hCross := (PairData.crossing_zero_of_active_of_noReach hr hT' ha').1
    exact mul_ne_zero hd.a0 hb0 hCross

theorem badR_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : BadR A B q)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) : False := by
  obtain ⟨d,hd⟩ := badR_witness A B hMin h hq hSource
  have hZ := badR_forces_R_Z_zero A B hMin h hq hd hSource
  obtain ⟨p,hpR,hpA1⟩ := R_reconstruct A B h hMin.1 1 (by rw [h.a1]; exact one_ne_zero)
  have hpA3 := R_offS_A3 A B hMin h hSource hpR (Or.inr hpA1)
  have hpI := R_inactive A B h hSource hpR
  have hpB3 := (mul_eq_zero.mp (hpI 3)).resolve_left hpA3
  have hpB1 := (mul_eq_zero.mp (hpI 1)).resolve_left hpA1
  have hpB0 : B p 0=0 := by have hh := hZ p hpR; unfold Z at hh; rw [hpB3,zero_sub,neg_eq_zero] at hh; exact hh
  have hpB2 : B p 2≠0 := by simpa [IsR,X,hpB0,hpB1] using hpR
  rcases badR_orientation A B hMin h hSource hpR hpB2 with hp|hp
  · exact hpA1 hp.a1
  · let A' := mirrorA A
    let B' := mirrorB B
    have hMin' := mirror_min A B hMin
    have h' := mirror_shape A B h
    have hSource' := mirror_source A B hSource
    obtain ⟨e,he⟩ := badR_witness A' B' hMin' h' hp hSource'
    have hdN' : (B'*A') d d≠0 := by rw [show B'*A'=B*A from mirror_gram A B]; exact hd.N
    obtain ⟨a,b,hspan⟩ := badR_allN_span A' B' hMin' he d hdN'
    have h1 := hspan 1
    have h2 := hspan 2
    change mirrorA A 1 d = a*mirrorA A 1 g+b*mirrorA A 1 p at h1
    change mirrorA A 2 d = a*mirrorA A 2 g+b*mirrorA A 2 p at h2
    rw [hp.a1,h'.a1,mul_one,mul_zero,add_zero] at h1
    rw [hp.a2,h'.a2,mul_one,mul_zero,add_zero] at h2
    have h0' : A 0 d=a := by simpa using h1
    have h2' : A 2 d=a := by simpa using h2
    exact hd.a0 (h0'.trans (h2'.symm.trans hd.a2))

theorem no_R_B2 [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) :
    ∀ q,IsR B q → B q 2=0 := by
  intro q hq
  by_contra hn
  rcases badR_orientation A B hMin h hSource hq hn with hh|hh
  · exact badR_impossible A B hMin h hh hSource
  · exact badR_impossible (mirrorA A) (mirrorB B) (mirror_min A B hMin)
      (mirror_shape A B h) hh (mirror_source A B hSource)

#print axioms no_R_B2

end SafeSerialFour.Source33
