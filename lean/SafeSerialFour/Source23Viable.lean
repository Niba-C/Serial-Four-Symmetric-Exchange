import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Quotient

open Matrix
namespace SafeSerialFour.Source23

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

open PairData

/-- Opposite residual axes can be interchanged without changing
compatibility or forbidden replacement products. -/
theorem axis_projected_forbidden
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (e : Fin 4) (h : Forbidden (U*A) (B*V) U V e) :
    Forbidden (axisU U*A) (B*axisV V) (axisU U) (axisV V) e := by
  have hA0 (d : J) : (axisU U*A) 0 d = (U*A) 1 d := rfl
  have hA1 (d : J) : (axisU U*A) 1 d = (U*A) 0 d := rfl
  have hB0 (d : J) : (B*axisV V) d 0 = (B*V) d 1 := rfl
  have hB1 (d : J) : (B*axisV V) d 1 = (B*V) d 0 := rfl
  intro d d' hd
  have hc : Compatible2 (U*A) (B*V) d d' := by
    obtain ⟨ha,hb⟩ := hd
    unfold detA2 at ha
    rw [hA0,hA1,hA0,hA1] at ha
    unfold detB2 at hb
    rw [hB0,hB1,hB0,hB1] at hb
    constructor
    · intro hn
      apply ha
      unfold detA2 at hn
      linear_combination -hn
    · intro hn
      apply hb
      unfold detB2 at hn
      linear_combination -hn
  have he := h d d' hc
  unfold extWeight2 at he ⊢
  rw [hA0,hA1,hB0,hB1]
  change ((U*A) 1 d * U 0 e - U 1 e * (U*A) 0 d) *
    ((B*V) d 1 * V e 0 - (B*V) d 0 * V e 1) = 0
  linear_combination he

theorem axis_projected_norm
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    {p p' : J} (h : NormalizedPair (U*A) (B*V) p p') :
    NormalizedPair (axisU U*A) (B*axisV V) p' p := by
  obtain ⟨⟨ha0,ha1,hb0,hb1⟩,⟨hc0,hc1,hd0,hd1⟩⟩ := h
  exact ⟨⟨hc1,hc0,hd1,hd0⟩,⟨ha1,ha0,hb1,hb0⟩⟩

/-- If a reconstructing R label co-occurs with g in an actual full
endpoint, the two literal reached row pairs force forbidden complements
and hence the oriented quotient restrictions on every L atom. -/
theorem reconstruct_viable_forces_L [SafeCharFour K]
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (E : PairEndpoint A B g q) :
    ∀ d, IsL A d → W B d = 0 ∧ v A d * Z B d = 0 := by
  have hr01 := reconstruct_reached01 A B h hq
  have hr12 := reconstruct_reached12 A B h hq
  have hf0 := E.reached_external_forbidden hNo hr12 (by decide : (0:Fin 4) ≠ 1) (by decide)
  have hf2 := E.reached_external_forbidden hNo hr01 (by decide : (2:Fin 4) ≠ 0) (by decide)
  have hf3 := E.reached_external_forbidden hNo hr01 (by decide : (3:Fin 4) ≠ 0) (by decide)
  have hc23 := (E.complementary_tests 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr01.1
  have hc03 := (E.complementary_tests 1 2 0 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr12.1
  have hh23 := forbidden_pair_opposite E.normalized hf2 hf3 hc23
  have hh03 := forbidden_pair_opposite E.normalized hf0 hf3 hc03
  rcases hh23 with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · have h0 : Off01 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact h0
      · exact False.elim (h3'.1 h3.1)
    exact reconstruct_quotient_forces_L A B h hq hAB E.U E.V E.kernel
      h0 h2 h3 E.normalized hf0 hf3
  · have h0 : Off10 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact False.elim (h3.1 h3'.1)
      · exact h0
    exact reconstruct_quotient_forces_L A B h hq hAB (axisU E.U) (axisV E.V)
      (axis_kernel E.kernel) (axis_off01 h0) (axis_off01 h2) (axis_off10 h3)
      (axis_projected_norm A B E.U E.V E.normalized)
      (axis_projected_forbidden A B E.U E.V 0 hf0)
      (axis_projected_forbidden A B E.U E.V 3 hf3)

/-- The first decisive V4 repair branch: no reconstructing R label with
the specified (nonzero A0) orientation lies in any actual full endpoint
with g. No pair Gram determinant is asserted nonzero. -/
theorem reconstruct_not_viable [SafeCharFour K]
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0) :
    ¬ Nonempty (PairEndpoint A B g q) := by
  rintro ⟨E⟩
  exact quotient_trace_contradiction A B hAB h hPair hSource hNN hNoDenseB
    (reconstruct_viable_forces_L A B h hq hAB hNo E)

#print axioms axis_projected_forbidden
#print axioms axis_projected_norm
#print axioms reconstruct_viable_forces_L
#print axioms reconstruct_not_viable

end SafeSerialFour.Source23
