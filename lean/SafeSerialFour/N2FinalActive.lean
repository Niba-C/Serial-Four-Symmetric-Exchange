import SafeSerialFour.SafeCharFour
import SafeSerialFour.N2FinalCoords
import SafeSerialFour.OSourceComplete

open Matrix
namespace SafeSerialFour.N2Final
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem shape_trace {g : J} {s t : K} (hg : Shape A B g s t) : (B*A) g g=s+t := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,hg.a0,hg.a1,hg.a2,hg.a3,hg.b0,hg.b1,hg.b2,hg.b3]

theorem exists_opp [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {s t : K} (h : Shape A B g s t) : ∃ p,Opp A B p := by
  have ht : (B*A) g g≠0 := by rw [shape_trace A B h]; exact h.trace_ne
  obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht
    (r:=0) (s:=1) (by decide) (by simp [h.a0,h.b0,h.s_ne]) (by simp [h.a1,h.b1,h.t_ne])
  obtain ⟨i,j,hij,hi0,hi1,hj0,hj1,hiA,hiB,hjA,hjB,hpA,hpB,hpAz,hpBz,_⟩ := hp.witness
  have hi2 : i=2 := by fin_cases i <;> simp_all [h.a0,h.a1,h.a2,h.a3,h.b0,h.b1,h.b2,h.b3,h.s_ne,h.t_ne]
  have hj3 : j=3 := by fin_cases j <;> simp_all [h.a0,h.a1,h.a2,h.a3]
  subst i; subst j
  exact ⟨p,⟨hpAz 0 (by decide),hpAz 1 (by decide),hpAz 2 (by decide),hpA,
    hpBz 0 (by decide),hpBz 1 (by decide),hpB,hpBz 3 (by decide)⟩⟩

/-- A nonzero Gram partner of an atom with both pure factors cannot have
a reached pair: the exact senior shape has one factor of the inactive
partner supported on three coordinates. -/
theorem opposite_pure_no_reach [SafeCharFour K] (hMin : MinimumFailure A B)
    {d p : J} (hp : Opp A B p) (hd : IsActive A B d)
    (hT : pairTerm (B*A) d p≠0) : ∀ i j,¬(framePair A B d p).Reach i j := by
  intro i j hr
  have hNo := minimum_noFlag A B hMin
  have hpI : ¬IsActive A B p := by
    rintro ⟨r,ha,hb⟩
    fin_cases r <;> simp_all [hp.a0,hp.a1,hp.a2,hp.b3]
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT ⟨i,j,hr⟩
  let C := (framePair A B d p).rowPerm σ
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨ C.swapFactors.OrderedSupport ∨
    C.swapFactors.swapLabels.OrderedSupport at hσ
  have hA (i : Fin 4) (hi : A i p≠0) : i=3 := by fin_cases i <;> simp_all [hp.a0,hp.a1,hp.a2]
  have hB (i : Fin 4) (hi : B p i≠0) : i=2 := by fin_cases i <;> simp_all [hp.b0,hp.b1,hp.b3]
  rcases hσ with hh|hh|hh|hh
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb0,_,hb2,_,_⟩ := hh
    exact (by decide : (0:Fin 4)≠2) (σ.injective ((hB (σ 0) hb0).trans (hB (σ 2) hb2).symm))
  · exact hpI ⟨σ 0,hh.1,hh.2.2.2.2.1⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha0,_,ha2,_,_⟩ := hh
    exact (by decide : (0:Fin 4)≠2) (σ.injective ((hA (σ 0) ha0).trans (hA (σ 2) ha2).symm))
  · exact hpI ⟨σ 0,hh.2.2.2.2.1,hh.1⟩

theorem opp_pair_formula {p : J} (hp : Opp A B p) (d : J) :
    pairTerm (B*A) d p= -(B d 3*A 3 p*(B p 2*A 2 d)) := by
  unfold pairTerm
  simp [Matrix.mul_apply,Fin.sum_univ_four,hp.a0,hp.a1,hp.a2,hp.b0,hp.b1,hp.b3]

theorem active2_B3_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {p d : J} (hp : Opp A B p) (ha : A 2 d*B d 2≠0) : B d 3=0 := by
  by_contra hn
  have hT : pairTerm (B*A) d p≠0 := by
    rw [opp_pair_formula A B hp]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hn hp.a3) (mul_ne_zero hp.b2 (mul_ne_zero_iff.mp ha).1))
  have hNo := opposite_pure_no_reach A B hMin hp ⟨2,(mul_ne_zero_iff.mp ha).1,(mul_ne_zero_iff.mp ha).2⟩ hT
  have ht : (framePair A B d p).gramDet≠0 := by rw [framePair_gram]; exact hT
  have he := (PairData.crossing_zero_of_active_of_noReach hNo ht (Or.inl ha : (framePair A B d p).Active 2)).1
  exact mul_ne_zero (mul_ne_zero_iff.mp ha).1 hp.b2 he

theorem active3_A2_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {p d : J} (hp : Opp A B p) (ha : A 3 d*B d 3≠0) : A 2 d=0 := by
  by_contra hn
  have hT : pairTerm (B*A) d p≠0 := by
    rw [opp_pair_formula A B hp]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp ha).2 hp.a3) (mul_ne_zero hp.b2 hn))
  have hNo := opposite_pure_no_reach A B hMin hp ⟨3,(mul_ne_zero_iff.mp ha).1,(mul_ne_zero_iff.mp ha).2⟩ hT
  have ht : (framePair A B d p).gramDet≠0 := by rw [framePair_gram]; exact hT
  have he := (PairData.crossing_zero_of_active_of_noReach hNo ht (Or.inl ha : (framePair A B d p).Active 3)).2
  exact mul_ne_zero hp.a3 (mul_ne_zero_iff.mp ha).2 he

theorem projected_active2 [SafeCharFour K] (hMin : MinimumFailure A B)
    {d : J} {s t : K} (ht : (B*A) d d≠0)
    (ha : A 2 d*B d 2≠0) (hb3 : B d 3=0) :
    IsActive (proA A) (proB B s t) d := by
  by_contra hn
  have hZ (i : Fin 2) : proA A i d*proB B s t d i=0 := by
    by_contra h
    exact hn ⟨i,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2⟩
  have hEq0 : B d 0≠0 → A 0 d=A 2 d := by
    intro h
    have he := hZ 0
    simp only [proA_zero,proB_zero,hb3,mul_zero,sub_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)
  have hEq1 : B d 1≠0 → A 1 d=A 2 d := by
    intro h
    have he := hZ 1
    simp only [proA_one,proB_one,hb3,mul_zero,sub_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h)
  obtain ⟨i,hi,hBi⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp ha).1 (mul_ne_zero_iff.mp ha).2).2
  have hB : B d 0≠0∨B d 1≠0 := by fin_cases i <;> simp_all
  rcases hB with hB0|hB1
  · have hA0 : A 0 d≠0 := by rw [hEq0 hB0]; exact (mul_ne_zero_iff.mp ha).1
    obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin d ht
      (r:=0) (s:=2) (by decide) (mul_ne_zero hA0 hB0) ha
    obtain ⟨i,j,_,_,_,hj0,hj2,_,_,hjA,hjB,_,_,_,_,_⟩ := hp.witness
    have hj1 : j=1 := by fin_cases j <;> simp_all
    subst j
    exact (mul_ne_zero_iff.mp ha).1 ((hEq1 hjB).symm.trans hjA)
  · have hA1 : A 1 d≠0 := by rw [hEq1 hB1]; exact (mul_ne_zero_iff.mp ha).1
    obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin d ht
      (r:=1) (s:=2) (by decide) (mul_ne_zero hA1 hB1) ha
    obtain ⟨i,j,_,_,_,hj1,hj2,_,_,hjA,hjB,_,_,_,_,_⟩ := hp.witness
    have hj0 : j=0 := by fin_cases j <;> simp_all
    subst j
    exact (mul_ne_zero_iff.mp ha).1 ((hEq0 hjB).symm.trans hjA)

theorem projected_active3 [SafeCharFour K] (hMin : MinimumFailure A B)
    {d : J} {s t : K} (hs : s≠0) (htt : t≠0) (ht : (B*A) d d≠0)
    (ha : A 3 d*B d 3≠0) (ha2 : A 2 d=0) :
    IsActive (proA A) (proB B s t) d := by
  by_contra hn
  have hZ (i : Fin 2) : proA A i d*proB B s t d i=0 := by
    by_contra h
    exact hn ⟨i,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2⟩
  have hEq0 : A 0 d≠0 → B d 0=s*B d 3 := by
    intro h
    have he := hZ 0
    simp only [proA_zero,proB_zero,ha2,sub_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h)
  have hEq1 : A 1 d≠0 → B d 1=t*B d 3 := by
    intro h
    have he := hZ 1
    simp only [proA_one,proB_one,ha2,sub_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h)
  obtain ⟨i,hi,hAi⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp ha).1 (mul_ne_zero_iff.mp ha).2).1
  have hA : A 0 d≠0∨A 1 d≠0 := by fin_cases i <;> simp_all
  rcases hA with hA0|hA1
  · have hB0 : B d 0≠0 := by rw [hEq0 hA0]; exact mul_ne_zero hs (mul_ne_zero_iff.mp ha).2
    obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin d ht
      (r:=0) (s:=3) (by decide) (mul_ne_zero hA0 hB0) ha
    obtain ⟨i,j,_,hi0,hi3,_,_,hiA,hiB,_,_,_,_,_,_,_⟩ := hp.witness
    have hi1 : i=1 := by fin_cases i <;> simp_all
    subst i
    exact mul_ne_zero htt (mul_ne_zero_iff.mp ha).2 ((hEq1 hiA).symm.trans hiB)
  · have hB1 : B d 1≠0 := by rw [hEq1 hA1]; exact mul_ne_zero htt (mul_ne_zero_iff.mp ha).2
    obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin d ht
      (r:=1) (s:=3) (by decide) (mul_ne_zero hA1 hB1) ha
    obtain ⟨i,j,_,hi1,hi3,_,_,hiA,hiB,_,_,_,_,_,_,_⟩ := hp.witness
    have hi0 : i=0 := by fin_cases i <;> simp_all
    subst i
    exact mul_ne_zero hs (mul_ne_zero_iff.mp ha).2 ((hEq0 hiA).symm.trans hiB)

#print axioms active2_B3_zero
#print axioms active3_A2_zero
#print axioms projected_active2
#print axioms projected_active3
end SafeSerialFour.N2Final
