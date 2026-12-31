import SafeSerialFour.SafeCharFour
import SafeSerialFour.AtomClassification
import SafeSerialFour.TracedRank

open scoped BigOperators Matrix

namespace SafeSerialFour

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

namespace Source23

variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Adapted coordinates for the repaired source A2/B3 orientation:
g has A=(1,1,0,0), B=γ(1,-1,1,0). -/
def x (d : J) : K := A 1 d
def y (d : J) : K := A 0 d - A 1 d + A 2 d
def u (d : J) : K := A 2 d
def v (d : J) : K := A 3 d
def X (d : J) : K := B d 0 + B d 1
def Y (d : J) : K := B d 0
def W (d : J) : K := B d 2 - B d 0
def Z (d : J) : K := B d 3

def IsL (d : J) : Prop := y A d ≠ 0
def IsR (d : J) : Prop := X B d ≠ 0
def IsNeutral (d : J) : Prop := y A d = 0 ∧ X B d = 0

theorem gram_adapted (d e : J) :
    (B*A) d e = X B d * x A e + Y B d * y A e +
      W B d * u A e + Z B d * v A e := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,x,y,u,v,X,Y,W,Z]
  ring

theorem sum_yY (hAB : A*B = 1) :
    (∑ d : J, y A d * Y B d) = 1 := by
  unfold y Y
  simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change (A*B) 0 0 - (A*B) 1 0 + (A*B) 2 0 = 1
  rw [hAB]
  simp [Matrix.one_apply]

/-- The two cross pairings have the adapted form even when γ is not one.
This explicitly preserves the global atom coefficient. -/
structure Shape (g : J) (γ : K) : Prop where
  gamma_ne : γ ≠ 0
  a0 : A 0 g = 1
  a1 : A 1 g = 1
  a2 : A 2 g = 0
  a3 : A 3 g = 0
  b0 : B g 0 = γ
  b1 : B g 1 = -γ
  b2 : B g 2 = γ
  b3 : B g 3 = 0

theorem forward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) g d = γ * y A d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0,h.b1,h.b2,h.b3,y]
  ring

theorem backward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) d g = X B d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a1,h.a2,h.a3,X]

theorem shape_trace {g : J} {γ : K} (h : Shape A B g γ) :
    (B*A) g g = 0 := by rw [forward_cross A B h]; simp [y,h.a0,h.a1,h.a2]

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

/-- R is inactive whenever g is a source of the active Gram graph. -/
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

/-- A genuinely reconstructing R atom exists on the first active
coordinate, and its B/A entries on the first three axes are forced.
No full-endpoint viability assumption is made. -/
theorem reconstruct_R {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B = 1)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) :
    ∃ q : J, IsR B q ∧ A 0 q ≠ 0 ∧ A 1 q = 0 ∧ A 2 q = -A 0 q ∧
      B q 0 = 0 ∧ B q 1 ≠ 0 ∧ B q 2 = 0 ∧ u A q ≠ 0 := by
  have he : A*(B*A)=A := by rw [← Matrix.mul_assoc,hAB,Matrix.one_mul]
  have hs := congrArg (fun M : Matrix (Fin 4) J K => M 0 g) he
  change (∑ d : J, A 0 d * (B*A) d g) = A 0 g at hs
  simp_rw [backward_cross A B h,h.a0] at hs
  obtain ⟨q,hq⟩ : ∃ q : J, A 0 q * X B q ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  obtain ⟨ha0,hX⟩ := mul_ne_zero_iff.mp hq
  have hR : IsR B q := hX
  have hi := R_inactive A B h hSource hR
  have hb0 : B q 0 = 0 := (mul_eq_zero.mp (hi 0)).resolve_left ha0
  have hb1 : B q 1 ≠ 0 := by simpa [X,hb0] using hX
  have ha1 : A 1 q = 0 := (mul_eq_zero.mp (hi 1)).resolve_right hb1
  have hy : y A q = 0 := (L_R_disjoint A B h hPair q).resolve_right hX
  have ha2 : A 2 q = -A 0 q := by
    unfold y at hy
    rw [ha1,sub_zero] at hy
    linear_combination hy
  have ha2ne : A 2 q ≠ 0 := by rw [ha2]; exact neg_ne_zero.mpr ha0
  have hb2 : B q 2 = 0 := (mul_eq_zero.mp (hi 2)).resolve_left ha2ne
  exact ⟨q,hR,ha0,ha1,ha2,hb0,hb1,hb2,ha2ne⟩

/-- If every L trace equals yY, the identity frame has a nonzero-trace L
label and a nonzero-trace neutral label. The two trace masses are really
1 and 3 (no cancellation or sign restriction is assumed). -/
theorem exists_L_N_and_neutral_N [SafeCharFour K] (hAB : A*B = 1)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hL : ∀ d, IsL A d → (B*A) d d = y A d * Y B d) :
    ∃ a b : J, IsL A a ∧ (B*A) a a ≠ 0 ∧ IsNeutral A B b ∧ (B*A) b b ≠ 0 := by
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J, y A a * Y B a ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a ≠ 0 := by rwa [hL a haL]
  have ht : ∑ d : J, (B*A) d d = (4:K) := gram_trace A B hAB
  have hd : ∑ d : J, ((B*A) d d - y A d * Y B d) = (3:K) := by
    rw [Finset.sum_sub_distrib,ht,hs]
    ring
  obtain ⟨b,hb⟩ : ∃ b : J, (B*A) b b - y A b * Y B b ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hd
    exact (SafeCharFour.three_ne (K:=K)) hd.symm
  have hy : y A b = 0 := by
    by_contra hn
    exact hb (by rw [hL b hn,sub_self])
  have hX : X B b = 0 := by
    by_contra hn
    exact hb (by rw [R_trace_zero A B h hSource hn,hy,zero_mul,sub_zero])
  have hbN : (B*A) b b ≠ 0 := by simpa [hy] using hb
  exact ⟨a,b,haL,haN,⟨hy,hX⟩,hbN⟩

end Source23
end SafeSerialFour

#print axioms SafeSerialFour.Source23.gram_adapted
#print axioms SafeSerialFour.Source23.L_R_disjoint
#print axioms SafeSerialFour.Source23.reconstruct_R
#print axioms SafeSerialFour.Source23.exists_L_N_and_neutral_N
