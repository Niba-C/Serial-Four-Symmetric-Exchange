import SafeSerialFour.SafeCharFour
import SafeSerialFour.AdjacentTwo

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section

variable {K D E : Type*} [Field K]
variable (A : Matrix (Fin 2) D K) (B : Matrix D (Fin 2) K)
variable (U : Matrix (Fin 2) E K) (V : Matrix E (Fin 2) K)

/-- An external label cannot replace any member of any actual residual common pair. -/
def Forbidden (e : E) : Prop :=
  ∀ g h : D, Compatible2 A B g h →
    extWeight2 A B g (fun i => U i e) (fun i => V e i) = 0

/-- The residual factors are normalized independently using a fixed common basis. -/
def NormalizedPair (g h : D) : Prop :=
  Diag00 A B g ∧ Diag11 A B h

variable {A B U V}

theorem normalizedPair_compatible {g h : D} (hn : NormalizedPair A B g h) :
    Compatible2 A B g h := by
  obtain ⟨⟨hg0,hg1,hb0,hb1⟩,⟨hh0,hh1,hc0,hc1⟩⟩ := hn
  constructor
  · simp [detA2,hg0,hg1,hh0,hh1]
  · simp [detB2,hb0,hb1,hc0,hc1]

theorem forbidden_inactive {g h : D} {e : E} (hn : NormalizedPair A B g h)
    (hf : Forbidden A B U V e) : ¬IsActive U V e := by
  obtain ⟨⟨hg0,hg1,hb0,hb1⟩,⟨hh0,hh1,hc0,hc1⟩⟩ := hn
  have hnorm : NormalizedPair A B g h :=
    ⟨⟨hg0,hg1,hb0,hb1⟩,⟨hh0,hh1,hc0,hc1⟩⟩
  have hc := normalizedPair_compatible hnorm
  intro hact
  obtain ⟨i,ha,hb⟩ := hact
  fin_cases i
  · have he := hf h g (compatible2_symm hc)
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hh1))
      (neg_ne_zero.mpr (mul_ne_zero hc1 hb)) (by
        simpa [extWeight2,hh0,hc0] using he)
  · have he := hf g h hc
    exact mul_ne_zero (mul_ne_zero hg0 ha) (mul_ne_zero hb0 hb) (by
      simpa [extWeight2,hg1,hb1] using he)

theorem forbidden_pair_opposite {g h : D} {e f : E}
    (hn : NormalizedPair A B g h) (he : Forbidden A B U V e)
    (hf : Forbidden A B U V f) (hc : Compatible2 U V e f) :
    (Off01 U V e ∧ Off10 U V f) ∨ (Off10 U V e ∧ Off01 U V f) := by
  rcases inactive2_offdiag (compatible2_bilateral_left hc) (forbidden_inactive hn he) with H | H
  · rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hc))
        (forbidden_inactive hn hf) with J | J
    · exact False.elim (hc.1 (by simp [detA2,H.2.1,J.2.1]))
    · exact Or.inl ⟨H,J⟩
  · rcases inactive2_offdiag (compatible2_bilateral_left (compatible2_symm hc))
        (forbidden_inactive hn hf) with J | J
    · exact Or.inr ⟨H,J⟩
    · exact False.elim (hc.1 (by simp [detA2,H.1,J.1]))

theorem active_diagonal_of_forbidden_opposite {g h d : D} {e f : E}
    (hn : NormalizedPair A B g h)
    (he : Forbidden A B U V e) (hf : Forbidden A B U V f)
    (h01 : Off01 U V e) (h10 : Off10 U V f)
    (hd : IsActive A B d) : Diag00 A B d ∨ Diag11 A B d := by
  obtain ⟨⟨hg0,hg1,hb0,hb1⟩,⟨hh0,hh1,hc0,hc1⟩⟩ := hn
  obtain ⟨i,ha,hb⟩ := hd
  fin_cases i
  · have hc : Compatible2 A B d h := by
      constructor
      · simp [detA2,hh0,hh1]
        exact ha
      · simp [detB2,hc0,hc1]
        exact hb
    have ha1 : A 1 d = 0 := by
      by_contra hn
      have hh := he d h hc
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h01.1 hn))
        (mul_ne_zero hb h01.2.2.2) (by
          simpa [extWeight2,h01.2.1,h01.2.2.1] using hh)
    have hb1' : B d 1 = 0 := by
      by_contra hn
      have hh := hf d h hc
      exact mul_ne_zero (mul_ne_zero ha h10.2.1)
        (neg_ne_zero.mpr (mul_ne_zero hn h10.2.2.1)) (by
          simpa [extWeight2,h10.1,h10.2.2.2,mul_comm] using hh)
    exact Or.inl ⟨ha,ha1,hb,hb1'⟩
  · have hc : Compatible2 A B d g := by
      constructor
      · simp [detA2,hg1,hg0]
        exact ha
      · simp [detB2,hb1,hb0]
        exact hb
    have ha0 : A 0 d = 0 := by
      by_contra hn
      have hh := hf d g hc
      exact mul_ne_zero (mul_ne_zero hn h10.2.1)
        (neg_ne_zero.mpr (mul_ne_zero hb h10.2.2.1)) (by
          simpa [extWeight2,h10.1,h10.2.2.2,mul_comm] using hh)
    have hb0' : B d 0 = 0 := by
      by_contra hn
      have hh := he d g hc
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h01.1 ha))
        (mul_ne_zero hn h01.2.2.2) (by
          simpa [extWeight2,h01.2.1,h01.2.2.1] using hh)
    exact Or.inr ⟨ha0,ha,hb0',hb⟩

theorem pure_of_forbidden_opposite {g h d : D} {e f : E}
    (hn : NormalizedPair A B g h)
    (he : Forbidden A B U V e) (hf : Forbidden A B U V f)
    (h01 : Off01 U V e) (h10 : Off10 U V f)
    (hd : IsBilateral A B d) : Pure2 A B d := by
  by_cases ha : IsActive A B d
  · rcases active_diagonal_of_forbidden_opposite hn he hf h01 h10 ha with H | H
    · exact ⟨Or.inr H.2.1,Or.inr H.2.2.2⟩
    · exact ⟨Or.inl H.1,Or.inl H.2.2.1⟩
  · rcases inactive2_offdiag hd ha with H | H
    · exact ⟨Or.inr H.2.1,Or.inl H.2.2.1⟩
    · exact ⟨Or.inl H.1,Or.inr H.2.2.2⟩

/-- The two opposite off-diagonal donor orientations cannot occur together. -/
theorem not_both_offdiag_of_forbidden {e : E}
    (he : Forbidden A B U V e) (h01 : Off01 U V e) :
    ¬(∃ g h : D, Off01 A B g ∧ Off10 A B h) := by
  rintro ⟨g,h,hg,hh⟩
  have hc : Compatible2 A B h g := by
    constructor
    · simp [detA2,hg.1,hg.2.1,hh.1,hh.2.1]
    · simp [detB2,hg.2.2.1,hg.2.2.2,hh.2.2.1,hh.2.2.2]
  have hz := he h g hc
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h01.1 hh.2.1))
    (mul_ne_zero hh.2.2.1 h01.2.2.2) (by
      simpa [extWeight2,h01.2.1,h01.2.2.1,hh.1,hh.2.2.2] using hz)

/-- The product of a normalized residual system under opposite forbidden atoms is triangular. -/
theorem triangular_of_forbidden_opposite [Fintype D] {g h : D} {e f : E}
    (hn : NormalizedPair A B g h)
    (he : Forbidden A B U V e) (hf : Forbidden A B U V f)
    (h01 : Off01 U V e) (h10 : Off10 U V f) :
    (A*B) 0 1 = 0 ∨ (A*B) 1 0 = 0 := by
  classical
  by_contra hbad
  push_neg at hbad
  have hex {i j : Fin 2} (hh : (A*B) i j ≠ 0) :
      ∃ d, A i d ≠ 0 ∧ B d j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hh
    rw [Matrix.mul_apply]
    exact Fintype.sum_eq_zero _ fun d => by
      by_cases hA : A i d = 0
      · simp [hA]
      · simp [h d hA]
  obtain ⟨d,hdA,hdB⟩ := hex hbad.1
  obtain ⟨d',hd'A,hd'B⟩ := hex hbad.2
  have hd := pure_of_forbidden_opposite hn he hf h01 h10 ⟨⟨0,hdA⟩,⟨1,hdB⟩⟩
  have hd' := pure_of_forbidden_opposite hn he hf h01 h10 ⟨⟨1,hd'A⟩,⟨0,hd'B⟩⟩
  exact not_both_offdiag_of_forbidden he h01 ⟨d,d',
    ⟨hdA,hd.1.resolve_left hdA,hd.2.resolve_right hdB,hdB⟩,
    ⟨hd'.1.resolve_right hd'A,hd'A,hd'B,hd'.2.resolve_left hd'B⟩⟩

theorem exists_not_forbidden [Fintype D] [Fintype E] [SafeCharFour K]
    (hC : A*B=U*V) (hdet : (A*B).det ≠ 0) :
    ∃ e, ¬Forbidden A B U V e := by
  obtain ⟨g,h,e,hgh,he⟩ := adjacent_ridge_two A B U V hC hdet
  refine ⟨e,fun hf => he (hf g h ?_)⟩
  exact mul_ne_zero_iff.mp hgh

end
end SafeSerialFour

#print axioms SafeSerialFour.forbidden_inactive
#print axioms SafeSerialFour.forbidden_pair_opposite
#print axioms SafeSerialFour.pure_of_forbidden_opposite
#print axioms SafeSerialFour.triangular_of_forbidden_opposite
#print axioms SafeSerialFour.exists_not_forbidden
