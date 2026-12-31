import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Types

open Matrix
namespace SerialFour.Source33
open PairData
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem typeS_reached01 {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : TypeS A B q) : (framePair A B g q).Reach 0 1 := by
  constructor
  · simp [pairWeight,minorA,minorB,framePair,h.a0,h.a1,h.b0,h.b1,hq.a0,hq.a1,hq.b0,hq.b1,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [alpha,framePair,h.a0,h.b0,h.gamma_ne]))

theorem typeS_reached13 {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : TypeS A B q) : (framePair A B g q).Reach 1 3 := by
  constructor
  · simp [pairWeight,minorA,minorB,framePair,h.a1,h.a3,h.b1,h.b3,hq.a1,hq.a3,hq.a0,hq.b1,hq.b3,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [alpha,framePair,h.a1,h.b1,h.gamma_ne]))

theorem typeS_oriented {g q : J} {γ : K} (h : Shape A B g γ) (hq : TypeS A B q)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h3 : Off01 U V 3) (h2 : Off10 U V 2) :
    A 2 q=0 ∧
    (∀ d,(U*A) 0 d=U 0 0*y A d) ∧
    (∀ d,(U*A) 1 d=U 1 2*u A d) ∧
    (∀ d,(B*V) d 0=V 2 0*W B d) ∧
    (∀ d,(B*V) d 1=-(V 0 1*Z B d)) ∧ (U*V) 1 0≠0 := by
  have ha2 : A 2 q=0 := by
    have he := congrFun hk.2.1 1
    have hh : U 1 2*A 2 q=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a1,h0.2.1,h3.2.1] using he
    exact (mul_eq_zero.mp hh).resolve_left h2.2.1
  have hU03 : U 0 3=U 0 0 := by
    have he := congrFun hk.2.1 0
    have hh : U 0 0*A 0 q + U 0 3*(-A 0 q)=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a1,hq.a3,ha2] using he
    apply mul_right_cancel₀ hq.a0
    linear_combination -hh
  have hU01 : U 0 1= -U 0 0 := by
    have he := congrFun hk.1 0
    have hh : U 0 0+U 0 1=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,h2.1] using he
    linear_combination hh
  have hU11 : U 1 1= -U 1 2 := by
    have he := congrFun hk.1 1
    have hh : U 1 1+U 1 2=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,h0.2.1] using he
    linear_combination hh
  have hV1 (i : Fin 2) : V 1 i=0 := by
    have he := congrFun hk.2.2.2 i
    have hh : B q 1*V 1 i=0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,hq.b0,hq.b2,hq.b3] using he
    exact (mul_eq_zero.mp hh).resolve_left hq.b1
  have hV31 : V 3 1= -V 0 1 := by
    have he := congrFun hk.2.2.1 1
    have hh : γ*V 0 1+γ*V 3 1=0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,hV1] using he
    apply mul_left_cancel₀ h.gamma_ne
    linear_combination hh
  refine ⟨ha2,?_,?_,?_,?_,?_⟩
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,y,hU03,hU01,h2.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,u,h0.2.1,h3.2.1,hU11]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,W,h0.2.2.1,h3.2.2.1,hV1,mul_comm]
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,Z,hV1,hV31,h2.2.2.2]
    ring
  · simp [Matrix.mul_apply,Fin.sum_univ_four,h0.2.1,h3.2.1,hV1,h2.2.1,h2.2.2.1]

theorem typeS_oriented_properties {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : TypeS A B q) (hAB : A*B=1)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h3 : Off01 U V 3) (h2 : Off10 U V 2)
    {p p' : J} (hNorm : NormalizedPair (U*A) (B*V) p p')
    (hf0 : Forbidden (U*A) (B*V) U V 0)
    (hf2 : Forbidden (U*A) (B*V) U V 2) :
    A 2 q=0 ∧ ∀ d, IsL A d → Z B d=0 ∧ W B d*u A d=0 := by
  obtain ⟨ha2,hA0,hA1,hB0,hB1,h10⟩ := typeS_oriented A B h hq U V hk h0 h3 h2
  have hprod : (U*A)*(B*V)=U*V := by
    rw [show (U*A)*(B*V)=U*(A*B)*V by simp only [Matrix.mul_assoc],hAB,Matrix.mul_one]
  obtain ⟨e,heA,heB⟩ : ∃ e,(U*A) 1 e≠0 ∧ (B*V) e 0≠0 := by
    by_contra hn
    push_neg at hn
    apply h10
    rw [←hprod,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : (U*A) 1 a=0
    · simp [ha]
    · simp [hn a ha]
  have heP := pure_of_forbidden_opposite hNorm hf0 hf2 h0 h2 ⟨⟨1,heA⟩,⟨0,heB⟩⟩
  have he : Off10 (U*A) (B*V) e :=
    ⟨heP.1.resolve_right heA,heA,heB,heP.2.resolve_left heB⟩
  refine ⟨ha2,?_⟩
  intro d hd
  have ha : (U*A) 0 d≠0 := by rw [hA0]; exact mul_ne_zero h0.1 hd
  have hz : Z B d=0 := by
    by_contra hn
    have hb : (B*V) d 1≠0 := by rw [hB1]; exact neg_ne_zero.mpr (mul_ne_zero h0.2.2.2 hn)
    have hp := pure_of_forbidden_opposite hNorm hf0 hf2 h0 h2 ⟨⟨0,ha⟩,⟨1,hb⟩⟩
    exact not_both_offdiag_of_forbidden hf0 h0
      ⟨d,e,⟨ha,hp.1.resolve_left ha,hp.2.resolve_right hb,hb⟩,he⟩
  refine ⟨hz,?_⟩
  by_cases hw : W B d=0
  · simp [hw]
  · have hb : (B*V) d 0≠0 := by rw [hB0]; exact mul_ne_zero h2.2.2.1 hw
    have hp := pure_of_forbidden_opposite hNorm hf0 hf2 h0 h2 ⟨⟨0,ha⟩,⟨0,hb⟩⟩
    have hz := hp.1.resolve_left ha
    rw [hA1] at hz
    rw [(mul_eq_zero.mp hz).resolve_left h2.2.1,mul_zero]

theorem typeS_properties [CharP K 3] {g q : J} {γ : K}
    (h : Shape A B g γ) (hq : TypeS A B q) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) (E : PairEndpoint A B g q) :
    A 2 q=0 ∧ ∀ d, IsL A d → Z B d=0 ∧ W B d*u A d=0 := by
  have hr01 := typeS_reached01 A B h hq
  have hr13 := typeS_reached13 A B h hq
  have hf0 := E.reached_external_forbidden hNo hr13 (by decide : (0:Fin 4)≠1) (by decide)
  have hf3 := E.reached_external_forbidden hNo hr01 (by decide : (3:Fin 4)≠0) (by decide)
  have hf2 := E.reached_external_forbidden hNo hr01 (by decide : (2:Fin 4)≠0) (by decide)
  have hc23 := (E.complementary_tests 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr01.1
  have hc02 := (E.complementary_tests 1 3 0 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr13.1
  rcases forbidden_pair_opposite E.normalized hf0 hf2 hc02 with ⟨h0,h2⟩ | ⟨h0,h2⟩
  · have h3 : Off01 E.U E.V 3 := by
      rcases forbidden_pair_opposite E.normalized hf2 hf3 hc23 with hh | hh
      · exact False.elim (hh.1.1 h2.1)
      · exact hh.2
    exact typeS_oriented_properties A B h hq hAB E.U E.V E.kernel h0 h3 h2 E.normalized hf0 hf2
  · have h3 : Off10 E.U E.V 3 := by
      rcases forbidden_pair_opposite E.normalized hf2 hf3 hc23 with hh | hh
      · exact hh.2
      · exact False.elim (h2.1 hh.1.1)
    exact typeS_oriented_properties A B h hq hAB (axisU E.U) (axisV E.V) (axis_kernel E.kernel)
      (axis_off01 h0) (axis_off01 h3) (axis_off10 h2)
      (Source23.axis_projected_norm A B E.U E.V E.normalized)
      (Source23.axis_projected_forbidden A B E.U E.V 0 hf0)
      (Source23.axis_projected_forbidden A B E.U E.V 2 hf2)

#print axioms typeS_oriented
#print axioms typeS_oriented_properties
#print axioms typeS_properties

end SerialFour.Source33
