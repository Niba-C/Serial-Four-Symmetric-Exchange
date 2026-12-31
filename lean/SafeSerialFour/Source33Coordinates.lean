import SafeSerialFour.Source32Main

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Adapted coordinates for the A3/B3 source orientation:
g A=(1,1,1,0), B=γ(1,-1,0,1). -/
def x (d : J) : K := A 1 d
def y (d : J) : K := A 0 d - A 1 d + A 3 d
def u (d : J) : K := A 2 d - A 1 d
def v (d : J) : K := A 3 d
def X (d : J) : K := B d 0 + B d 1 + B d 2
def Y (d : J) : K := B d 0
def W (d : J) : K := B d 2
def Z (d : J) : K := B d 3 - B d 0

def IsL (d : J) : Prop := y A d ≠ 0
def IsR (d : J) : Prop := X B d ≠ 0
def IsNeutral (d : J) : Prop := y A d = 0 ∧ X B d = 0

structure Shape (g : J) (γ : K) : Prop where
  gamma_ne : γ ≠ 0
  a0 : A 0 g = 1
  a1 : A 1 g = 1
  a2 : A 2 g = 1
  a3 : A 3 g = 0
  b0 : B g 0 = γ
  b1 : B g 1 = -γ
  b2 : B g 2 = 0
  b3 : B g 3 = γ

theorem adapted_gram (d e : J) :
    (B*A) d e = X B d * x A e + Y B d * y A e +
      W B d * u A e + Z B d * v A e := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,x,y,u,v,X,Y,W,Z]
  ring

theorem sum_y_col (hAB : A*B=1) (i : Fin 4) :
    (∑ d : J, y A d * B d i) = (1 : Matrix (Fin 4) (Fin 4) K) 0 i -
      (1 : Matrix (Fin 4) (Fin 4) K) 1 i + (1 : Matrix (Fin 4) (Fin 4) K) 3 i := by
  unfold y
  rw [show (∑ d : J, (A 0 d - A 1 d + A 3 d) * B d i) =
      (A*B) 0 i - (A*B) 1 i + (A*B) 3 i by
    simp [Matrix.mul_apply,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]]
  rw [hAB]

theorem forward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) g d = γ * y A d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0,h.b1,h.b2,h.b3,y]
  ring

theorem backward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) d g = X B d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a1,h.a2,h.a3,X]

theorem shape_trace {g : J} {γ : K} (h : Shape A B g γ) :
    (B*A) g g = 0 := by rw [forward_cross A B h]; simp [y,h.a0,h.a1,h.a3]

theorem L_R_disjoint {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0) (d : J) :
    y A d = 0 ∨ X B d = 0 := by
  have hp := hPair d
  unfold pairTerm at hp
  rw [shape_trace A B h,forward_cross A B h,backward_cross A B h,zero_mul,
    zero_sub,neg_eq_zero] at hp
  rcases mul_eq_zero.mp hp with hp | hp
  · exact Or.inl ((mul_eq_zero.mp hp).resolve_left h.gamma_ne)
  · exact Or.inr hp

theorem R_inactive {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    {d : J} (hd : IsR B d) : ∀ i, A i d * B d i = 0 := by
  intro i
  by_contra hn
  exact hd ((backward_cross A B h d).symm.trans (hSource d ⟨i,hn⟩))

theorem R_trace_zero {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    {d : J} (hd : IsR B d) : (B*A) d d = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm]
  exact R_inactive A B h hSource hd i


theorem R_reconstruct {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (i : Fin 4) (hi : A i g ≠ 0) :
    ∃ q : J, IsR B q ∧ A i q ≠ 0 := by
  have he : A*(B*A)=A := by rw [← Matrix.mul_assoc,hAB,Matrix.one_mul]
  have hs := congrArg (fun M : Matrix (Fin 4) J K => M i g) he
  change (∑ d : J, A i d * (B*A) d g) = A i g at hs
  simp_rw [backward_cross A B h] at hs
  obtain ⟨q,hq⟩ : ∃ q : J, A i q * X B q ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact hi hs.symm
  exact ⟨q,(mul_ne_zero_iff.mp hq).2,(mul_ne_zero_iff.mp hq).1⟩

#print axioms adapted_gram
#print axioms sum_y_col
#print axioms R_reconstruct

end SafeSerialFour.Source33