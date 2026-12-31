import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Active

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
open PairData
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure TypeS (q : J) : Prop where
  a0 : A 0 q≠0
  a1 : A 1 q=0
  a3 : A 3 q = -A 0 q
  b0 : B q 0=0
  b1 : B q 1≠0
  b2 : B q 2=0
  b3 : B q 3=0

structure TypeK (q : J) : Prop where
  a0 : A 0 q≠0
  a1 : A 1 q=0
  a2 : A 2 q=0
  a3 : A 3 q = -A 0 q
  b0 : B q 0=0
  b1 : B q 1=0
  b2 : B q 2≠0
  b3 : B q 3=0

theorem both_nonzero_not_viable [CharP K 3] {g q : J} {γ : K}
    (h : Shape A B g γ) (E : PairEndpoint A B g q) (hNo : ¬ SerialFlag A B)
    (hSource : ∀ d, (∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (ha0 : A 0 q≠0) (ha1 : A 1 q≠0) : False := by
  have hi := R_inactive A B h hSource hq
  have hb0 := (mul_eq_zero.mp (hi 0)).resolve_left ha0
  have hb1 := (mul_eq_zero.mp (hi 1)).resolve_left ha1
  have hb2 : B q 2≠0 := by simpa [IsR,X,hb0,hb1] using hq
  have ha2 := (mul_eq_zero.mp (hi 2)).resolve_right hb2
  have r0 : (framePair A B g q).Reach 2 0 := by
    constructor
    · simp [pairWeight,minorA,minorB,framePair,h.a0,h.a2,h.b0,h.b2,ha0,ha2,hb0,hb2,h.gamma_ne]
    · exact Or.inr (Or.inl (by simp [alpha,framePair,h.a0,h.b0,h.gamma_ne]))
  have r1 : (framePair A B g q).Reach 2 1 := by
    constructor
    · simp [pairWeight,minorA,minorB,framePair,h.a1,h.a2,h.b1,h.b2,ha1,ha2,hb1,hb2,h.gamma_ne]
    · exact Or.inr (Or.inl (by simp [alpha,framePair,h.a1,h.b1,h.gamma_ne]))
  exact no_star_of_missing A B E hNo (c:=2) (i:=0) (j:=1) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr ⟨h.b2,by rw [h.b3]; exact h.gamma_ne⟩) r0 r1

/-- The complete viable reconstructing R classification in the first
orientation. The mirror is obtained by the explicit row chart. -/
theorem viable_R_first [CharP K 3] {g q : J} {γ : K}
    (h : Shape A B g γ) (E : PairEndpoint A B g q) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ d,pairTerm (B*A) g d=0)
    (hSource : ∀ d, (∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (ha0 : A 0 q≠0) : TypeS A B q ∨ TypeK A B q := by
  have ha1 : A 1 q=0 := by
    by_contra hn
    exact both_nonzero_not_viable A B h E hNo hSource hq ha0 hn
  have hy := (L_R_disjoint A B h hPair q).resolve_right hq
  have ha3 : A 3 q = -A 0 q := by unfold y at hy; rw [ha1,sub_zero] at hy; linear_combination hy
  have ha3n := neg_ne_zero.mpr ha0
  have hi := R_inactive A B h hSource hq
  have hb0 := (mul_eq_zero.mp (hi 0)).resolve_left ha0
  have hb3 : B q 3=0 := (mul_eq_zero.mp (hi 3)).resolve_left (by rwa [ha3])
  by_cases hb2 : B q 2=0
  · have hb1 : B q 1≠0 := by simpa [IsR,X,hb0,hb2] using hq
    exact Or.inl ⟨ha0,ha1,ha3,hb0,hb1,hb2,hb3⟩
  · have ha2 := (mul_eq_zero.mp (hi 2)).resolve_right hb2
    have hb1 : B q 1=0 := by
      by_contra hn
      have r0 : (framePair A B g q).Reach 0 2 := by
        constructor
        · simp [pairWeight,minorA,minorB,framePair,h.a0,h.a2,h.b0,h.b2,ha0,ha2,hb0,hb2,h.gamma_ne]
        · exact Or.inl (Or.inl (by simp [alpha,framePair,h.a0,h.b0,h.gamma_ne]))
      have r1 : (framePair A B g q).Reach 3 1 := by
        constructor
        · simp [pairWeight,minorA,minorB,framePair,h.a1,h.a3,h.b1,h.b3,ha1,ha3,hb3,hn,ha0,h.gamma_ne]
        · exact Or.inr (Or.inl (by simp [alpha,framePair,h.a1,h.b1,h.gamma_ne]))
      exact no_disjoint_reach A B E hNo (c:=3) (i:=1) (j:=0) (l:=2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        h.a3 (by rw [h.a1]; exact one_ne_zero) (by rw [h.a0]; exact one_ne_zero)
        (by rw [h.a2]; exact one_ne_zero) r1 r0
    exact Or.inr ⟨ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3⟩

theorem viable_R_pure_if_offS {g q : J} {γ : K}
    (h : Shape A B g γ) (hPair : ∀ d,pairTerm (B*A) g d=0)
    (hSource : ∀ d, (∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hA : ∀ d,∃ i,A i d≠0)
    (hq : IsR B q) (ha0 : A 0 q=0) (ha1 : A 1 q=0) :
    A 2 q≠0 ∧ A 3 q=0 ∧ B q 2=0 := by
  have hy := (L_R_disjoint A B h hPair q).resolve_right hq
  have ha3 : A 3 q=0 := by simpa [y,ha0,ha1] using hy
  have ha2 : A 2 q≠0 := by
    obtain ⟨i,hi⟩ := hA q
    fin_cases i <;> simp_all
  exact ⟨ha2,ha3,(mul_eq_zero.mp (R_inactive A B h hSource hq 2)).resolve_left ha2⟩

#print axioms both_nonzero_not_viable
#print axioms viable_R_first
#print axioms viable_R_pure_if_offS

end SerialFour.Source33
