import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33BadR

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem badR_witness [CharP K 3] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : BadR A B q)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) :
    ∃ d, BadRWitness A B g q d := by
  obtain ⟨C⟩ := RCut_exists A B hMin h hSource hq.R
    (R_offS_absent A B hMin h hSource hq.R (Or.inl hq.a0)) (pureR_single A B hMin h hSource)
  have hpure : PureR A B C.p := by
    obtain ⟨E⟩ := pairEndpoint_of_range A B C.f C.detA C.detB (R_ne_g A B h C.pR) C.gf C.pf
    exact viable_R_pure A B hMin h C.pR hSource E
  have hRank : (columnBlock A C.S).rank=2 := by
    by_contra hn
    have hR1:=C.rankA
    have hR2:=C.rankB
    have hR3:=C.rankSum
    obtain ⟨a,b,hs⟩ := C.lowB_span A B h (by omega)
    exact hq.b2 (by simp [hs,h.b2,hpure.b2])
  obtain ⟨d,a,b,hb,_,_,_,_,hdNeu,hspan,⟨E⟩⟩ := C.lowA_pick A B h hMin hSource hq.R hRank
  have hbx : b*A 0 q≠0 := mul_ne_zero hb hq.a0
  have hd0 : A 0 d=a+b*A 0 q := by simp [hspan,h.a0]
  have hd1 : A 1 d=a := by simp [hspan,h.a1,hq.a1]
  have hd2 : A 2 d=a := by simp [hspan,h.a2,hq.a2]
  have hd3 : A 3 d= -(b*A 0 q) := by simp [hspan,h.a3,hq.a3]
  obtain ⟨hB3,hGeom⟩ := neutral_selected_geometry A B h E (minimum_noFlag A B hMin)
    hSource (minimum_bilateral A B hMin).2 hdNeu (by rw [hd3]; exact neg_ne_zero.mpr hbx)
  have hG : B d 0≠0 ∧ B d 1=0 ∧ B d 2= -B d 0 := by
    rcases hGeom with hh|hh
    · exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
    · exact False.elim (hbx (by have he:=hh.2.2.2; rw [hd2,hd0] at he; linear_combination -he))
  have ht : (B*A) d d≠0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hd0,hd1,hd2,hd3,hG.2.1,hG.2.2,hB3]
    simp only [zero_mul,zero_add,add_zero]
    intro he
    apply mul_ne_zero hG.1 hbx
    linear_combination he
  have ha : a=0 := by
    by_contra hn
    have hdA1 : A 1 d≠0 := by rwa [hd1]
    have hdA2 : A 2 d≠0 := by rwa [hd2]
    have hdA3 : A 3 d≠0 := by rw [hd3]; exact neg_ne_zero.mpr hbx
    have hdB2 : B d 2≠0 := by rw [hG.2.2]; exact neg_ne_zero.mpr hG.1
    have hqTrace := R_trace_zero A B h hSource hq.R
    have hdq : (B*A) d q≠0 := by simp [Matrix.mul_apply,Fin.sum_univ_four,hq.a1,hq.a2,hB3,hG.1,hq.a0]
    have hqd : (B*A) q d≠0 := by
      rw [Matrix.mul_apply,Fin.sum_univ_four,hq.b0,hq.b3,hd1,hd2]
      simp only [zero_mul,zero_add,add_zero]
      intro he
      apply mul_ne_zero hq.R hn
      unfold X
      rw [hq.b0,zero_add]
      linear_combination he
    have hT : pairTerm (B*A) d q≠0 := by
      unfold pairTerm
      rw [hqTrace,mul_zero,zero_sub,neg_ne_zero]
      exact mul_ne_zero hdq hqd
    by_cases hr : ∃ i j,(framePair A B d q).Reach i j
    · obtain ⟨r,hr⟩ := reachable_partner_pureA A B hMin ⟨2,hdA2,hdB2⟩ hT hr
        (i:=1) (j:=2) (k:=3) (by decide) (by decide) (by decide) hdA1 hdA2 hdA3
      have hr0 : (0:Fin 4)=r := by by_contra hn; exact hq.a0 (hr 0 hn)
      exact neg_ne_zero.mpr hq.a0 (hq.a3.symm.trans (hr 3 (by rw [←hr0]; decide)))
    · push_neg at hr
      have hT' : (framePair A B d q).gramDet≠0 := by rw [framePair_gram]; exact hT
      have ha' : (framePair A B d q).Active 2 := Or.inl (mul_ne_zero hdA2 hdB2)
      have he := (PairData.crossing_zero_of_active_of_noReach hr hT' ha').1
      exact mul_ne_zero hdA2 hq.b2 he
  refine ⟨d,⟨ht,by simpa [hd0,ha] using hbx,hd1.trans ha,hd2.trans ha,by simp [hd0,hd3,ha],
    hG.1,hG.2.1,hG.2.2,hB3,?_,⟨b,hb,?_⟩⟩⟩
  · intro e he
    have heS := C.lowA_annihilator A B h hMin hSource hq.R hRank e he
    exact C.lowA_span A B h (R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq.R).1 hRank e heS
  · intro i
    simp [hspan,ha]

theorem badR_allN_span [CharP K 3] (hMin : MinimumFailure A B)
    {g q d : J} (hd : BadRWitness A B g q d) :
    ∀ e,(B*A) e e≠0 → ∃ a b : K,∀ i,A i e=a*A i g+b*A i q := by
  intro e he
  obtain ⟨c,hc,hcSpan⟩ := hd.proportional
  have hed := (cross_nonzero_of_traced_pair he hd.N (minimum_trace_pair_zero A B hMin e d he hd.N)).1
  have heq : (B*A) e q≠0 := by
    intro hz
    apply hed
    rw [Matrix.mul_apply]
    simp_rw [hcSpan,mul_left_comm (B e _) c,←Finset.mul_sum]
    change c*(B*A) e q=0
    rw [hz,mul_zero]
  exact hd.spanQ e heq

#print axioms badR_witness
#print axioms badR_allN_span

end SerialFour.Source33
