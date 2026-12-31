import SafeSerialFour.Source23Trace
import SafeSerialFour.FlagFour

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour.Source23
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Forced entries of a reconstructing R label on the first three rows. -/
structure ReconstructShape (q : J) : Prop where
  a0 : A 0 q ≠ 0
  a1 : A 1 q = 0
  a2 : A 2 q = -A 0 q
  b0 : B q 0 = 0
  b1 : B q 1 ≠ 0
  b2 : B q 2 = 0

theorem reconstruct_shape_exists {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) :
    ∃ q : J, ReconstructShape A B q := by
  obtain ⟨q,_,h0,h1,h2,h3,h4,h5,_⟩ := reconstruct_R A B h hAB hPair hSource
  exact ⟨q,⟨h0,h1,h2,h3,h4,h5⟩⟩

theorem reconstruct_reached01 {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : ReconstructShape A B q) : (framePair A B g q).Reach 0 1 := by
  constructor
  · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
    simp [h.a0,h.a1,h.b0,h.b1,hq.a1,hq.b0,hq.a0,hq.b1,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a0,h.b0,h.gamma_ne]))

theorem reconstruct_reached12 {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : ReconstructShape A B q) : (framePair A B g q).Reach 1 2 := by
  constructor
  · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
    simp [h.a1,h.a2,h.b1,h.b2,hq.a1,hq.a2,hq.b2,hq.a0,hq.b1,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a1,h.b1,h.gamma_ne]))

/-- The explicit oriented 2D projected chart for a viable reconstructing
R donor. The three forbidden external axes have types E12,E12,E21;
the kernel identities then force the exact pair of adapted coordinates,
up to nonzero scalar factors. -/
theorem reconstruct_oriented_quotient
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hker : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h2 : Off01 U V 2) (h3 : Off10 U V 3) :
    (∀ d, (U*A) 0 d = U 0 0 * y A d) ∧
    (∀ d, (U*A) 1 d = U 1 3 * v A d) ∧
    (∀ d, (B*V) d 0 = V 3 0 * Z B d) ∧
    (∀ d, (B*V) d 1 = -(V 0 1 * W B d)) := by
  have hU11 : U 1 1 = 0 := by
    have he := congrFun hker.1 1
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,
      h.a0,h.a1,h.a2,h.a3,h0.2.1,h2.2.1] using he
  have hV10 : V 1 0 = 0 := by
    have he := congrFun hker.2.2.1 0
    have hh : -γ * V 1 0 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,
        h.b0,h.b1,h.b2,h.b3,h0.2.2.1,h2.2.2.1] using he
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h.gamma_ne)
  have hAq3 : A 3 q = 0 := by
    have he := congrFun hker.2.1 1
    have hh : U 1 3 * A 3 q = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a1,
        h0.2.1,h2.2.1,hU11] using he
    exact (mul_eq_zero.mp hh).resolve_left h3.2.1
  have hBq3 : B q 3 = 0 := by
    have he := congrFun hker.2.2.2 0
    have hh : B q 3 * V 3 0 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,hq.b0,hq.b2,hV10] using he
    exact (mul_eq_zero.mp hh).resolve_right h3.2.2.1
  have hU02 : U 0 2 = U 0 0 := by
    have he := congrFun hker.2.1 0
    have hh : U 0 0 * A 0 q + U 0 2 * (-A 0 q) = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a1,hq.a2,hAq3] using he
    apply mul_right_cancel₀ hq.a0
    linear_combination -hh
  have hU01 : U 0 1 = -U 0 0 := by
    have he := congrFun hker.1 0
    have hh : U 0 0 + U 0 1 = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3] using he
    linear_combination hh
  have hV11 : V 1 1 = 0 := by
    have he := congrFun hker.2.2.2 1
    have hh : B q 1 * V 1 1 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,hq.b0,hq.b2,hBq3] using he
    exact (mul_eq_zero.mp hh).resolve_left hq.b1
  have hV21 : V 2 1 = -V 0 1 := by
    have he := congrFun hker.2.2.1 1
    have hh : γ * V 0 1 + γ * V 2 1 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,hV11] using he
    apply mul_left_cancel₀ h.gamma_ne
    linear_combination hh
  refine ⟨?_,?_,?_,?_⟩
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,y,hU01,hU02,h3.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,v,h0.2.1,h2.2.1,hU11]
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,Z,h0.2.2.1,h2.2.2.1,hV10,mul_comm]
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,W,hV11,hV21,h3.2.2.2]
    ring

/-- The quotient forces W=0 and vZ=0 on every L atom. The key exclusion
is actual absence of the opposite pure residual orientation, not an
assumption about the sign of the aggregate or its invertibility. -/
theorem reconstruct_quotient_forces_L
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hAB : A*B=1)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hker : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h2 : Off01 U V 2) (h3 : Off10 U V 3)
    {p p' : J} (hNorm : NormalizedPair (U*A) (B*V) p p')
    (hf0 : Forbidden (U*A) (B*V) U V 0)
    (hf3 : Forbidden (U*A) (B*V) U V 3) :
    ∀ d, IsL A d → W B d = 0 ∧ v A d * Z B d = 0 := by
  obtain ⟨hA0,hA1,hB0,hB1⟩ := reconstruct_oriented_quotient A B h hq U V hker h0 h2 h3
  let Ar := U*A
  let Br := B*V
  have hProd : Ar*Br = U*V := by
    dsimp [Ar,Br]
    rw [show (U*A)*(B*V) = U*(A*B)*V by simp only [Matrix.mul_assoc],
      hAB,Matrix.mul_one]
  have hProd10 : (Ar*Br) 1 0 ≠ 0 := by
    have hU11 : U 1 1 = 0 := by
      have he := congrFun hker.1 1
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,
        h.a0,h.a1,h.a2,h.a3,h0.2.1,h2.2.1] using he
    rw [hProd,Matrix.mul_apply,Fin.sum_univ_four]
    simp [h0.2.1,h2.2.1,hU11,h3.2.1,h3.2.2.1]
  obtain ⟨e,heA,heB⟩ : ∃ e, Ar 1 e ≠ 0 ∧ Br e 0 ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hProd10
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hA : Ar 1 j = 0
    · simp [hA]
    · simp [hn j hA]
  have hePure := pure_of_forbidden_opposite hNorm hf0 hf3 h0 h3
    ⟨⟨1,heA⟩,⟨0,heB⟩⟩
  have he : Off10 Ar Br e :=
    ⟨hePure.1.resolve_right heA,heA,heB,hePure.2.resolve_left heB⟩
  intro d hd
  have hdA : Ar 0 d ≠ 0 := by
    rw [show Ar 0 d = U 0 0 * y A d from hA0 d]
    exact mul_ne_zero h0.1 hd
  have hdW : W B d = 0 := by
    by_contra hn
    have hdB : Br d 1 ≠ 0 := by
      rw [show Br d 1 = -(V 0 1 * W B d) from hB1 d]
      exact neg_ne_zero.mpr (mul_ne_zero h0.2.2.2 hn)
    have hpure := pure_of_forbidden_opposite hNorm hf0 hf3 h0 h3
      ⟨⟨0,hdA⟩,⟨1,hdB⟩⟩
    exact not_both_offdiag_of_forbidden hf0 h0
      ⟨d,e,⟨hdA,hpure.1.resolve_left hdA,hpure.2.resolve_right hdB,hdB⟩,he⟩
  refine ⟨hdW,?_⟩
  by_cases hz : Z B d = 0
  · simp [hz]
  · have hdB : Br d 0 ≠ 0 := by
      rw [show Br d 0 = V 3 0 * Z B d from hB0 d]
      exact mul_ne_zero h3.2.2.1 hz
    have hpure := pure_of_forbidden_opposite hNorm hf0 hf3 h0 h3
      ⟨⟨0,hdA⟩,⟨0,hdB⟩⟩
    have hA1' := hpure.1.resolve_left hdA
    change (U*A) 1 d = 0 at hA1'
    rw [hA1 d] at hA1'
    have hv := (mul_eq_zero.mp hA1').resolve_left h3.2.1
    simp [hv]

#print axioms reconstruct_reached01
#print axioms reconstruct_reached12
#print axioms reconstruct_oriented_quotient
#print axioms reconstruct_quotient_forces_L

end SafeSerialFour.Source23
