import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Star

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
open PairData
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem active3_not_viable [CharP K 3] {g d : J} {γ : K}
    (h : Shape A B g γ) (E : PairEndpoint A B g d)
    (hNo : ¬ SerialFlag A B)
    (hSource : ∀ e, (∃ i,A i e*B e i≠0) → (B*A) e g=0)
    (ha : A 3 d ≠ 0) (hb : B d 3 ≠ 0) : False := by
  have hX : X B d=0 := (backward_cross A B h d).symm.trans (hSource d ⟨3,mul_ne_zero ha hb⟩)
  have hsum : (B d 0-B d 3)+(B d 1+B d 3)+B d 2=0 := by
    unfold X at hX
    linear_combination hX
  have r0 : B d 0-B d 3≠0 → (framePair A B g d).Reach 3 0 := by
    intro h0
    constructor
    · unfold pairWeight minorA minorB framePair
      simp [h.a0,h.a3,h.b0,h.b3,ha,h.gamma_ne]
      intro he
      apply mul_ne_zero h.gamma_ne h0
      linear_combination he
    · exact Or.inl (Or.inr (by exact mul_ne_zero ha hb))
  have r1 : B d 1+B d 3≠0 → (framePair A B g d).Reach 3 1 := by
    intro h1
    constructor
    · unfold pairWeight minorA minorB framePair
      simp only [framePair]
      rw [h.a3,h.a1,h.b3,h.b1]
      simp only [zero_mul,one_mul,zero_sub,mul_ne_zero_iff,neg_ne_zero]
      exact ⟨⟨ha,one_ne_zero⟩,by
        intro he
        apply mul_ne_zero h.gamma_ne h1
        linear_combination he⟩
    · exact Or.inl (Or.inr (by exact mul_ne_zero ha hb))
  have r2 : B d 2≠0 → (framePair A B g d).Reach 3 2 := by
    intro h2
    constructor
    · unfold pairWeight minorA minorB framePair
      simp [h.a2,h.a3,h.b2,h.b3,ha,h.gamma_ne,h2]
    · exact Or.inl (Or.inr (by exact mul_ne_zero ha hb))
  have h01 : B d 0-B d 3=0 ∨ B d 1+B d 3=0 := by
    by_contra hn
    push_neg at hn
    exact no_star_of_missing A B E hNo (c:=3) (i:=0) (j:=1) (l:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨h.a3,by rw [h.a2]; exact one_ne_zero⟩) (r0 hn.1) (r1 hn.2)
  have h02 : B d 0-B d 3=0 ∨ B d 2=0 := by
    by_contra hn
    push_neg at hn
    exact no_star_of_missing A B E hNo (c:=3) (i:=0) (j:=2) (l:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨h.a3,by rw [h.a1]; exact one_ne_zero⟩) (r0 hn.1) (r2 hn.2)
  have h12 : B d 1+B d 3=0 ∨ B d 2=0 := by
    by_contra hn
    push_neg at hn
    exact no_star_of_missing A B E hNo (c:=3) (i:=1) (j:=2) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨h.a3,by rw [h.a0]; exact one_ne_zero⟩) (r1 hn.1) (r2 hn.2)
  have h0 : B d 0=B d 3 := by
    apply sub_eq_zero.mp
    by_contra hn
    have he1 := h01.resolve_left hn
    have he2 := h02.resolve_left hn
    rw [he1,he2,add_zero,add_zero] at hsum
    exact hn hsum
  have h1 : B d 1= -B d 3 := by
    by_contra hn
    have hz : B d 1+B d 3≠0 := by intro he; apply hn; linear_combination he
    have he2 := h12.resolve_left hz
    rw [h0,sub_self,zero_add,he2,add_zero] at hsum
    exact hz hsum
  have h2 : B d 2=0 := by rw [h0,h1,sub_self,neg_add_cancel,zero_add,zero_add] at hsum; exact hsum
  have hp : ∀ i, γ * B d i = B d 3 * B g i := by
    intro i
    fin_cases i <;> simp [h0,h1,h2,h.b0,h.b1,h.b2,h.b3] <;> ring
  have hg' := congrFun (E.right_on 0) 1
  have hd' := congrFun (E.right_on 1) 1
  rw [E.first] at hg'
  rw [E.second] at hd'
  change (∑ i : Fin 4, B g i * E.rightInv i 1)=0 at hg'
  change (∑ i : Fin 4, B d i * E.rightInv i 1)=1 at hd'
  apply h.gamma_ne
  calc
    γ = γ*(∑ i : Fin 4, B d i * E.rightInv i 1) := by rw [hd',mul_one]
    _ = ∑ i : Fin 4, (γ * B d i)*E.rightInv i 1 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ i : Fin 4, (B d 3 * B g i)*E.rightInv i 1 := by simp_rw [hp]
    _ = B d 3*(∑ i : Fin 4, B g i*E.rightInv i 1) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 0 := by rw [hg',mul_zero]

#print axioms active3_not_viable
end SerialFour.Source33
