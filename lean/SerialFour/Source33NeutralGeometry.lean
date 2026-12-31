import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33RCutPick

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Actual senior reachable-pair shape specializes to a pure A partner
when the active atom has at least three nonzero A coordinates. -/
theorem reachable_partner_pureA [CharP K 3] (hMin : MinimumFailure A B)
    {d p : J} (hd : IsActive A B d) (hT : pairTerm (B*A) d p≠0)
    (hReach : ∃ i j,(framePair A B d p).Reach i j)
    {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : A i d≠0) (hj : A j d≠0) (hk : A k d≠0) :
    ∃ r : Fin 4,∀ s≠r,A s p=0 := by
  have hNo := minimum_noFlag A B hMin
  have hpI : ¬IsActive A B p := fun hAct=>hT (senior_pair_zero_of_noFlag A B hMin.1 hNo hd hAct)
  obtain ⟨σ,hσ⟩ := senior_reachable_shape_of_noFlag A B hMin.1 hNo hT hReach
  let C := (framePair A B d p).rowPerm σ
  change C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
    C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport at hσ
  rcases hσ with h|h|h|h
  · obtain ⟨_,_,_,_,_,_,_,_,hc0,hc1,hc2,hc3,_,_,_,_,_⟩ := h
    refine ⟨σ 1,?_⟩
    intro s hs
    obtain ⟨r,rfl⟩ := σ.surjective s
    fin_cases r
    · exact hc0
    · exact False.elim (hs rfl)
    · exact hc2
    · exact hc3
  · exact False.elim (hpI ⟨σ 0,h.1,h.2.2.2.2.1⟩)
  · obtain ⟨_,_,_,_,_,_,ha2,ha3,_,_,_,_,_,_,_,_,_⟩ := h
    have hh (s : Fin 4) (hs : A s d≠0) : s=σ 0 ∨ s=σ 1 := by
      obtain ⟨r,rfl⟩ := σ.surjective s
      fin_cases r
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hs ha2)
      · exact False.elim (hs ha3)
    have h1 := hh i hi
    have h2 := hh j hj
    have h3 := hh k hk
    omega
  · exact False.elim (hpI ⟨σ 0,h.2.2.2.2.1,h.1⟩)

/-- An actual R-cut-selected neutral label with A3≠0 has B3=0 and
exactly one nonzero S-row B entry. The two orientations force the
corresponding A equality by disjoint reached-pair exclusion. -/
theorem neutral_selected_geometry [CharP K 3] {g d : J} {γ : K}
    (h : Shape A B g γ) (E : PairEndpoint A B g d)
    (hNo : ¬SerialFlag A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hB : ∀ d,∃ i,B d i≠0)
    (hd : IsNeutral A B d) (ha3 : A 3 d≠0) :
    B d 3=0 ∧
      ((B d 0≠0 ∧ B d 1=0 ∧ B d 2= -B d 0 ∧ A 2 d=A 1 d) ∨
       (B d 1≠0 ∧ B d 0=0 ∧ B d 2= -B d 1 ∧ A 2 d=A 0 d)) := by
  have hb3 : B d 3=0 := by
    by_contra hn
    exact active3_not_viable A B h E hNo hSource ha3 hn
  have reach30 : B d 0≠0 → (framePair A B g d).Reach 3 0 := by
    intro hb
    constructor
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,h.a0,h.a3,h.b0,h.b3,hb3,ha3,hb,h.gamma_ne]
    · exact Or.inr (Or.inl (by simp [PairData.alpha,framePair,h.a0,h.b0,h.gamma_ne]))
  have reach31 : B d 1≠0 → (framePair A B g d).Reach 3 1 := by
    intro hb
    constructor
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,h.a1,h.a3,h.b1,h.b3,hb3,ha3,hb,h.gamma_ne]
    · exact Or.inr (Or.inl (by simp [PairData.alpha,framePair,h.a1,h.b1,h.gamma_ne]))
  have hX := hd.2
  unfold X at hX
  have hBoth : ¬(B d 0≠0∧B d 1≠0) := by
    rintro ⟨h0,h1⟩
    exact no_star_of_missing A B E hNo (c:=3) (i:=0) (j:=1) (l:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨h.a3,by rw [h.a2]; exact one_ne_zero⟩) (reach30 h0) (reach31 h1)
  refine ⟨hb3,?_⟩
  by_cases hb0 : B d 0=0
  · have hb1 : B d 1≠0 := by
      by_contra hn
      have hb2 : B d 2=0 := by simpa [hb0,hn] using hX
      obtain ⟨i,hi⟩ := hB d
      fin_cases i <;> simp_all
    have hb2 : B d 2= -B d 1 := by rw [hb0,zero_add] at hX; linear_combination hX
    have haeq : A 2 d=A 0 d := by
      by_contra hn
      have hr : (framePair A B g d).Reach 0 2 := by
        constructor
        · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,h.a0,h.a2,h.b0,h.b2,hb0,hb2,hb1,h.gamma_ne,sub_ne_zero.mpr hn]
        · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a0,h.b0,h.gamma_ne]))
      exact no_disjoint_reach A B E hNo (c:=3) (i:=1) (j:=0) (l:=2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h.a3 (by rw [h.a1]; exact one_ne_zero) (by rw [h.a0]; exact one_ne_zero)
        (by rw [h.a2]; exact one_ne_zero) (reach31 hb1) hr
    exact Or.inr ⟨hb1,hb0,hb2,haeq⟩
  · have hb1 : B d 1=0 := by by_contra hn; exact hBoth ⟨hb0,hn⟩
    have hb2 : B d 2= -B d 0 := by rw [hb1,add_zero] at hX; linear_combination hX
    have haeq : A 2 d=A 1 d := by
      by_contra hn
      have hr : (framePair A B g d).Reach 1 2 := by
        constructor
        · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,h.a1,h.a2,h.b1,h.b2,hb1,hb2,hb0,h.gamma_ne,sub_ne_zero.mpr hn]
        · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a1,h.b1,h.gamma_ne]))
      exact no_disjoint_reach A B E hNo (c:=3) (i:=0) (j:=1) (l:=2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h.a3 (by rw [h.a0]; exact one_ne_zero) (by rw [h.a1]; exact one_ne_zero)
        (by rw [h.a2]; exact one_ne_zero) (reach30 hb0) hr
    exact Or.inl ⟨hb0,hb1,hb2,haeq⟩

#print axioms reachable_partner_pureA
#print axioms neutral_selected_geometry

end SerialFour.Source33
