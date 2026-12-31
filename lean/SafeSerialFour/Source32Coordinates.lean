import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Main
import SafeSerialFour.OSourceSink
import SafeSerialFour.LocalEndpoint

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Adapted coordinates for the OTHER source orientation, A3/B2:
g A=(1,1,1,0), B=γ(1,-1,0,0). -/
def x (d : J) : K := A 1 d
def y (d : J) : K := A 0 d - A 1 d
def u (d : J) : K := A 2 d - A 1 d
def v (d : J) : K := A 3 d
def X (d : J) : K := B d 0 + B d 1 + B d 2
def Y (d : J) : K := B d 0
def W (d : J) : K := B d 2
def Z (d : J) : K := B d 3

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
  b3 : B g 3 = 0

theorem adapted_gram (d e : J) :
    (B*A) d e = X B d * x A e + Y B d * y A e +
      W B d * u A e + Z B d * v A e := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,x,y,u,v,X,Y,W,Z]
  ring

theorem sum_yY (hAB : A*B=1) : (∑ d : J, y A d * Y B d) = 1 := by
  unfold y Y
  rw [show (∑ d : J, (A 0 d - A 1 d) * B d 0) =
      (A*B) 0 0 - (A*B) 1 0 by simp [Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib]]
  rw [hAB]
  simp [Matrix.one_apply]

theorem forward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) g d = γ * y A d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.b0,h.b1,h.b2,h.b3,y]
  ring

theorem backward_cross {g : J} {γ : K} (h : Shape A B g γ) (d : J) :
    (B*A) d g = X B d := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,h.a0,h.a1,h.a2,h.a3,X]

theorem shape_trace {g : J} {γ : K} (h : Shape A B g γ) :
    (B*A) g g = 0 := by rw [forward_cross A B h]; simp [y,h.a0,h.a1]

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

structure Reconstruct (q : J) : Prop where
  a0 : A 0 q ≠ 0
  a1 : A 1 q = A 0 q
  a2 : A 2 q = 0
  b0 : B q 0 = 0
  b1 : B q 1 = 0
  b2 : B q 2 ≠ 0

theorem reconstruct_of_R {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (q : J) (hq : IsR B q) (ha : A 0 q ≠ 0) : Reconstruct A B q := by
  have hy := (L_R_disjoint A B h hPair q).resolve_right hq
  have he : A 1 q = A 0 q := (sub_eq_zero.mp hy).symm
  have hi := R_inactive A B h hSource hq
  have hb0 := (mul_eq_zero.mp (hi 0)).resolve_left ha
  have hb1 := (mul_eq_zero.mp (hi 1)).resolve_left (by rwa [he])
  have hb2 : B q 2 ≠ 0 := by simpa [IsR,X,hb0,hb1] using hq
  exact ⟨ha,he,(mul_eq_zero.mp (hi 2)).resolve_right hb2,hb0,hb1,hb2⟩

theorem reconstruct_exists {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) :
    ∃ q : J, Reconstruct A B q := by
  have he : A*(B*A)=A := by rw [← Matrix.mul_assoc,hAB,Matrix.one_mul]
  have hs := congrArg (fun M : Matrix (Fin 4) J K => M 0 g) he
  change (∑ d : J, A 0 d * (B*A) d g) = A 0 g at hs
  simp_rw [backward_cross A B h,h.a0] at hs
  obtain ⟨q,hq⟩ : ∃ q : J, A 0 q * X B q ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  exact ⟨q,reconstruct_of_R A B h hPair hSource q (mul_ne_zero_iff.mp hq).2
    (mul_ne_zero_iff.mp hq).1⟩

/-- The three exact geometric properties shared by the principal3 and
no-principal3 branches of the A3/B2 source proof. -/
structure SourceProperties : Prop where
  reconstruct_missing : ∀ q, Reconstruct A B q → A 3 q = 0
  L_B2_zero : ∀ d, IsL A d → B d 2 = 0
  L_B3_A3_zero : ∀ d, IsL A d → B d 3 ≠ 0 → A 3 d = 0

theorem L_mass {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hProp : SourceProperties A B) (d : J) (hd : IsL A d) :
    (B*A) d d = y A d * Y B d := by
  have hX := (L_R_disjoint A B h hPair d).resolve_left hd
  have hw : W B d = 0 := hProp.L_B2_zero d hd
  have hz : Z B d * v A d = 0 := by
    by_cases hz : Z B d = 0
    · simp [hz]
    · have hv : v A d = 0 := hProp.L_B3_A3_zero d hd hz
      simp [hv]
  rw [adapted_gram A B,hX,hw,hz]
  ring

theorem trace_masses [SafeCharFour K] {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hProp : SourceProperties A B) :
    ∃ a b : J, IsL A a ∧ (B*A) a a ≠ 0 ∧ IsNeutral A B b ∧ (B*A) b b ≠ 0 := by
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J, y A a * Y B a ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a ≠ 0 := by rwa [L_mass A B h hPair hProp a haL]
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
    exact hb (by rw [L_mass A B h hPair hProp b hn,sub_self])
  have hX : X B b = 0 := by
    by_contra hn
    exact hb (by rw [R_trace_zero A B h hSource hn,hy,zero_mul,sub_zero])
  have hbN : (B*A) b b ≠ 0 := by simpa [hy] using hb
  exact ⟨a,b,haL,haN,⟨hy,hX⟩,hbN⟩

/-- Every traced L donor has a nonzero B3 entry, and every traced neutral
donor has a nonzero A3 entry, by the actual mutual nonzero traced Gram
pairing. -/
theorem L_neutral_cross {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hProp : SourceProperties A B) {a b : J}
    (haL : IsL A a) (haN : (B*A) a a ≠ 0)
    (hbNtr : IsNeutral A B b) (hbN : (B*A) b b ≠ 0) :
    B a 3 ≠ 0 ∧ A 3 b ≠ 0 := by
  have hc := (cross_nonzero_of_traced_pair haN hbN (hNN a b haN hbN)).1
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  have haW : W B a = 0 := hProp.L_B2_zero a haL
  rw [adapted_gram A B,haX,haW,hbNtr.1] at hc
  simp only [zero_mul,mul_zero,zero_add,add_zero] at hc
  exact mul_ne_zero_iff.mp hc

#print axioms adapted_gram
#print axioms reconstruct_exists
#print axioms trace_masses
#print axioms L_neutral_cross

end SafeSerialFour.Source32
