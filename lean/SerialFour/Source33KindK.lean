import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33KindSFinish

open Matrix
namespace SerialFour.Source33
open PairData
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure KindKProperties : Prop where
  pureA : ∀ d, ((-u A d≠0 ∨ y A d-u A d≠0) ∧ (Z B d≠0 ∨ X B d-W B d≠0)) →
    u A d=0 ∨ y A d-u A d=0
  pureB : ∀ d, ((-u A d≠0 ∨ y A d-u A d≠0) ∧ (Z B d≠0 ∨ X B d-W B d≠0)) →
    Z B d=0 ∨ X B d-W B d=0
  no21 : ∀ d, y A d-u A d≠0 → Z B d=0

theorem typeK_reached02 {g p : J} {γ : K} (h : Shape A B g γ)
    (hp : TypeK A B p) : (framePair A B g p).Reach 0 2 := by
  constructor
  · simp [pairWeight,minorA,minorB,framePair,h.a0,h.a2,h.b0,h.b2,hp.a0,hp.a2,hp.b0,hp.b2,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [alpha,framePair,h.a0,h.b0,h.gamma_ne]))

theorem typeK_oriented {g p : J} {γ : K} (h : Shape A B g γ) (hp : TypeK A B p)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g p).Kernel U V)
    (h1 : Off01 U V 1) (h3 : Off10 U V 3) :
    (∀ d,(U*A) 0 d = -(U 0 1*u A d)) ∧
    (∀ d,(U*A) 1 d = U 1 3*(y A d-u A d)) ∧
    (∀ d,(B*V) d 0 = V 3 0*Z B d) ∧
    (∀ d,(B*V) d 1 = V 1 1*(X B d-W B d)) ∧ (U*V) 0 1≠0 := by
  have hU00 : U 0 0=0 := by
    have he := congrFun hk.2.1 0
    have hh : U 0 0*A 0 p=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hp.a1,hp.a2,h3.1] using he
    exact (mul_eq_zero.mp hh).resolve_right hp.a0
  have hU10 : U 1 0=U 1 3 := by
    have he := congrFun hk.2.1 1
    have hh : U 1 0*A 0 p+U 1 3*(-A 0 p)=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hp.a1,hp.a2,hp.a3] using he
    apply mul_right_cancel₀ hp.a0
    linear_combination hh
  have hU02 : U 0 2= -U 0 1 := by
    have he := congrFun hk.1 0
    have hh : U 0 1+U 0 2=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,hU00] using he
    linear_combination hh
  have hU12 : U 1 2= -U 1 3 := by
    have he := congrFun hk.1 1
    have hh : U 1 3+U 1 2=0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,hU10,h1.2.1] using he
    linear_combination hh
  have hV2 (i : Fin 2) : V 2 i=0 := by
    have he := congrFun hk.2.2.2 i
    have hh : B p 2*V 2 i=0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,hp.b0,hp.b1,hp.b3] using he
    exact (mul_eq_zero.mp hh).resolve_left hp.b2
  have hV00 : V 0 0= -V 3 0 := by
    have he := congrFun hk.2.2.1 0
    have hh : γ*V 0 0+γ*V 3 0=0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,h1.2.2.1] using he
    apply mul_left_cancel₀ h.gamma_ne
    linear_combination hh
  have hV01 : V 0 1=V 1 1 := by
    have he := congrFun hk.2.2.1 1
    have hh : γ*V 0 1+(-γ)*V 1 1=0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,h3.2.2.2] using he
    apply mul_left_cancel₀ h.gamma_ne
    linear_combination hh
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,u,hU00,hU02,h3.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,y,u,hU10,hU12,h1.2.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,Z,hV00,hV2,h1.2.2.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,X,W,hV01,hV2,h3.2.2.2]
    ring
  · simp [Matrix.mul_apply,Fin.sum_univ_four,hU00,hV2,h3.1,h1.1,h1.2.2.2]

theorem typeK_oriented_properties {g p : J} {γ : K}
    (h : Shape A B g γ) (hp : TypeK A B p) (hAB : A*B=1)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g p).Kernel U V)
    (h1 : Off01 U V 1) (h3 : Off10 U V 3)
    {a b : J} (hNorm : NormalizedPair (U*A) (B*V) a b)
    (hf1 : Forbidden (U*A) (B*V) U V 1)
    (hf3 : Forbidden (U*A) (B*V) U V 3) : KindKProperties A B := by
  obtain ⟨hA0,hA1,hB0,hB1,h01⟩ := typeK_oriented A B h hp U V hk h1 h3
  have hA0' (d : J) : (U*A) 0 d=0 ↔ u A d=0 := by rw [hA0]; simp [h1.1]
  have hA1' (d : J) : (U*A) 1 d=0 ↔ y A d-u A d=0 := by rw [hA1]; simp [h3.2.1]
  have hB0' (d : J) : (B*V) d 0=0 ↔ Z B d=0 := by rw [hB0]; simp [h3.2.2.1]
  have hB1' (d : J) : (B*V) d 1=0 ↔ X B d-W B d=0 := by rw [hB1]; simp [h1.2.2.2]
  have hProd : (U*A)*(B*V)=U*V := by
    rw [show (U*A)*(B*V)=U*(A*B)*V by simp only [Matrix.mul_assoc],hAB,Matrix.mul_one]
  obtain ⟨e,heA,heB⟩ : ∃ e,(U*A) 0 e≠0 ∧ (B*V) e 1≠0 := by
    by_contra hn
    push_neg at hn
    apply h01
    rw [←hProd,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro d _
    by_cases ha : (U*A) 0 d=0
    · simp [ha]
    · simp [hn d ha]
  have heP := pure_of_forbidden_opposite hNorm hf1 hf3 h1 h3 ⟨⟨0,heA⟩,⟨1,heB⟩⟩
  have he : Off01 (U*A) (B*V) e :=
    ⟨heA,heP.1.resolve_left heA,heP.2.resolve_right heB,heB⟩
  have hbil (d : J) (hd : ((-u A d≠0∨y A d-u A d≠0)∧(Z B d≠0∨X B d-W B d≠0))) :
      (∃ i,(U*A) i d≠0) ∧ (∃ j,(B*V) d j≠0) := by
    constructor
    · rcases hd.1 with hh|hh
      · exact ⟨0,fun hz=>hh (by rw [(hA0' d).mp hz,neg_zero])⟩
      · exact ⟨1,fun hz=>hh ((hA1' d).mp hz)⟩
    · rcases hd.2 with hh|hh
      · exact ⟨0,fun hz=>hh ((hB0' d).mp hz)⟩
      · exact ⟨1,fun hz=>hh ((hB1' d).mp hz)⟩
  refine ⟨?_,?_,?_⟩
  · intro d hd
    simpa only [hA0' d,hA1' d] using (pure_of_forbidden_opposite hNorm hf1 hf3 h1 h3 (hbil d hd)).1
  · intro d hd
    simpa only [hB0' d,hB1' d] using (pure_of_forbidden_opposite hNorm hf1 hf3 h1 h3 (hbil d hd)).2
  · intro d hd
    by_contra hz
    have ha : (U*A) 1 d≠0 := fun he=>hd ((hA1' d).mp he)
    have hb : (B*V) d 0≠0 := fun he=>hz ((hB0' d).mp he)
    have hp := pure_of_forbidden_opposite hNorm hf1 hf3 h1 h3 ⟨⟨1,ha⟩,⟨0,hb⟩⟩
    exact not_both_offdiag_of_forbidden hf1 h1 ⟨e,d,he,⟨hp.1.resolve_right ha,ha,hb,hp.2.resolve_left hb⟩⟩

theorem typeK_properties [CharP K 3] {g p : J} {γ : K}
    (h : Shape A B g γ) (hp : TypeK A B p) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) (E : PairEndpoint A B g p) : KindKProperties A B := by
  have hr02 := typeK_reached02 A B h hp
  have hf1 := E.reached_external_forbidden hNo hr02 (by decide : (1:Fin 4)≠0) (by decide)
  have hf3 := E.reached_external_forbidden hNo hr02 (by decide : (3:Fin 4)≠0) (by decide)
  have hc := (E.complementary_tests 0 2 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr02.1
  rcases forbidden_pair_opposite E.normalized hf1 hf3 hc with ⟨h1,h3⟩ | ⟨h1,h3⟩
  · exact typeK_oriented_properties A B h hp hAB E.U E.V E.kernel h1 h3 E.normalized hf1 hf3
  · exact typeK_oriented_properties A B h hp hAB (axisU E.U) (axisV E.V) (axis_kernel E.kernel)
      (axis_off01 h1) (axis_off10 h3) (Source23.axis_projected_norm A B E.U E.V E.normalized)
      (Source23.axis_projected_forbidden A B E.U E.V 1 hf1)
      (Source23.axis_projected_forbidden A B E.U E.V 3 hf3)

#print axioms typeK_properties

end SerialFour.Source33
