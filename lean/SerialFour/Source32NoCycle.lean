import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source32Bridge
import SerialFour.CharThreeSource23Endpoint
import SerialFour.PairChartSymmetry

open Matrix
namespace SerialFour.Source32
open SerialFour.PairData

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem reconstruct_reached02 {g q : J} {γ : K}
    (h : Shape A B g γ) (hq : Reconstruct A B q) :
    (framePair A B g q).Reach 0 2 := by
  constructor
  · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
    simp [h.a0,h.a2,h.b0,h.b2,hq.a2,hq.b0,hq.b2,hq.a0,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a0,h.b0,h.gamma_ne]))

theorem reconstruct_reached12 {g q : J} {γ : K}
    (h : Shape A B g γ) (hq : Reconstruct A B q) :
    (framePair A B g q).Reach 1 2 := by
  constructor
  · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
    simp [h.a1,h.a2,h.b1,h.b2,hq.a1,hq.a2,hq.b1,hq.b2,hq.a0,h.gamma_ne]
  · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a1,h.b1,h.gamma_ne]))

/-- Exact oriented chart of the viable reconstructing R label in the
other orientation. The forbidden axes 0,1 have E12 type and axis 3 E21.
The actual projected kernel forces A3q=0 and the explicit projected
coordinates, with no hypothesis of an invertible aggregate. -/
theorem reconstruct_oriented_quotient
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : Reconstruct A B q)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hker : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h1 : Off01 U V 1) (h3 : Off10 U V 3) :
    A 3 q = 0 ∧
    (∀ d, (U*A) 0 d = U 0 0 * y A d) ∧
    (∀ d, (U*A) 1 d = U 1 3 * v A d) ∧
    (∀ d, (B*V) d 0 = V 2 0 * W B d + V 3 0 * Z B d) := by
  have hU12 : U 1 2 = 0 := by
    have he := congrFun hker.1 1
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,
      h.a0,h.a1,h.a2,h.a3,h0.2.1,h1.2.1] using he
  have hAq3 : A 3 q = 0 := by
    have he := congrFun hker.2.1 1
    have hh : U 1 3 * A 3 q = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a2,h0.2.1,h1.2.1,hU12] using he
    exact (mul_eq_zero.mp hh).resolve_left h3.2.1
  have hU01 : U 0 1 = -U 0 0 := by
    have he := congrFun hker.2.1 0
    have hh : U 0 0 * A 0 q + U 0 1 * A 0 q = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hq.a1,hq.a2,hAq3] using he
    apply mul_right_cancel₀ hq.a0
    linear_combination hh
  have hU02 : U 0 2 = 0 := by
    have he := congrFun hker.1 0
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,hU01] using he
  refine ⟨hAq3,?_,?_,?_⟩
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,y,hU01,hU02,h3.1]
    ring
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,v,h0.2.1,h1.2.1,hU12]
  · intro d
    simp [Matrix.mul_apply,Fin.sum_univ_four,W,Z,h0.2.2.1,h1.2.2.1]
    ring

theorem reconstruct_oriented_purity
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : Reconstruct A B q)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hker : (framePair A B g q).Kernel U V)
    (h0 : Off01 U V 0) (h1 : Off01 U V 1) (h3 : Off10 U V 3)
    {p p' : J} (hNorm : NormalizedPair (U*A) (B*V) p p')
    (hf0 : Forbidden (U*A) (B*V) U V 0)
    (hf3 : Forbidden (U*A) (B*V) U V 3) :
    A 3 q = 0 ∧ (∀ d, IsL A d → W B d = 0 → Z B d ≠ 0 → A 3 d = 0) := by
  obtain ⟨hAq,hA0,hA1,hB0⟩ := reconstruct_oriented_quotient A B h hq U V hker h0 h1 h3
  refine ⟨hAq,?_⟩
  intro d hd hW hZ
  have ha : (U*A) 0 d ≠ 0 := by rw [hA0]; exact mul_ne_zero h0.1 hd
  have hb : (B*V) d 0 ≠ 0 := by rw [hB0,hW,mul_zero,zero_add]; exact mul_ne_zero h3.2.2.1 hZ
  have hpure := pure_of_forbidden_opposite hNorm hf0 hf3 h0 h3 ⟨⟨0,ha⟩,⟨0,hb⟩⟩
  have hh := hpure.1.resolve_left ha
  rw [hA1] at hh
  exact (mul_eq_zero.mp hh).resolve_left h3.2.1

/-- Actual viable pair g,q has the quotient purity consequences,
with either residual axis orientation handled by the verified chart
symmetry. -/
theorem reconstruct_viable_purity [CharP K 3]
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : Reconstruct A B q)
    (hNo : ¬ SerialFlag A B) (E : PairEndpoint A B g q) :
    A 3 q = 0 ∧ (∀ d, IsL A d → W B d = 0 → Z B d ≠ 0 → A 3 d = 0) := by
  have hr02 := reconstruct_reached02 A B h hq
  have hr12 := reconstruct_reached12 A B h hq
  have hf0 := E.reached_external_forbidden hNo hr12 (by decide : (0:Fin 4)≠1) (by decide)
  have hf1 := E.reached_external_forbidden hNo hr02 (by decide : (1:Fin 4)≠0) (by decide)
  have hf3 := E.reached_external_forbidden hNo hr02 (by decide : (3:Fin 4)≠0) (by decide)
  have hc13 := (E.complementary_tests 0 2 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr02.1
  have hc03 := (E.complementary_tests 1 2 0 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr12.1
  have hh13 := forbidden_pair_opposite E.normalized hf1 hf3 hc13
  have hh03 := forbidden_pair_opposite E.normalized hf0 hf3 hc03
  rcases hh13 with ⟨h1,h3⟩ | ⟨h1,h3⟩
  · have h0 : Off01 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact h0
      · exact False.elim (h3'.1 h3.1)
    exact reconstruct_oriented_purity A B h hq E.U E.V E.kernel h0 h1 h3 E.normalized hf0 hf3
  · have h0 : Off10 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact False.elim (h3.1 h3'.1)
      · exact h0
    exact reconstruct_oriented_purity A B h hq (axisU E.U) (axisV E.V)
      (axis_kernel E.kernel) (axis_off01 h0) (axis_off01 h1) (axis_off10 h3)
      (Source23.axis_projected_norm A B E.U E.V E.normalized)
      (Source23.axis_projected_forbidden A B E.U E.V 0 hf0)
      (Source23.axis_projected_forbidden A B E.U E.V 3 hf3)

theorem properties_of_no_cycle [CharP K 3] {g : J} {γ : K}
    (h : Shape A B g γ) (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hPartner : ActualPartnerGate A B)
    (hA : ∀ d, ∃ i, A i d ≠ 0) (hB : ∀ d, ∃ i, B d i ≠ 0)
    (hNo3 : NoRegularCross A B) : SourceProperties A B := by
  obtain ⟨q,hq⟩ := reconstruct_exists A B h hAB hPair hSource
  obtain ⟨E⟩ := reconstruct_viable_no3 A B h hq hAB hPair hSource hNN hPartner hA hB hNo3
  obtain ⟨hq3,hpurity⟩ := reconstruct_viable_purity A B h hq hNo E
  have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1,hq.b2]
  have hqu : u A q ≠ 0 := by simp [u,hq.a1,hq.a2,hq.a0]
  have hW (d : J) (hd : IsL A d) : B d 2 = 0 := by
    have he := hNo3 d q hd hqR
    unfold regularCross v at he
    rw [hq3,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hqu
  refine ⟨?_,hW,?_⟩
  · intro p hp
    obtain ⟨F⟩ := reconstruct_viable_no3 A B h hp hAB hPair hSource hNN hPartner hA hB hNo3
    exact (reconstruct_viable_purity A B h hp hNo F).1
  · intro d hd hZ
    exact hpurity d hd (hW d hd) hZ

#print axioms reconstruct_oriented_quotient
#print axioms reconstruct_viable_purity
#print axioms properties_of_no_cycle

end SerialFour.Source32
