import SerialFour.Source23Quotient
import SerialFour.CharThreeSource23Base
import SerialFour.TripleEndpoint
import SerialFour.DetFour

open Matrix
open scoped BigOperators
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
open PairData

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
theorem reconstruct_viable_data
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (E : PairEndpoint A B g q) :
    A 3 q = 0 ∧ B q 3 = 0 ∧
      (∀ d, IsL A d → W B d = 0 ∧ v A d * Z B d = 0) := by
  have hzero (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
      (hk : (framePair A B g q).Kernel U V)
      (h0 : Off01 U V 0) (h2 : Off01 U V 2) (h3 : Off10 U V 3) :
      A 3 q = 0 ∧ B q 3 = 0 := by
    obtain ⟨_,ha,hb,_⟩ := reconstruct_oriented_quotient A B h hq U V hk h0 h2 h3
    have hA := congrFun hk.2.1 1
    have hB := congrFun hk.2.2.2 0
    change (U*A) 1 q = 0 at hA
    change (B*V) q 0 = 0 at hB
    rw [ha q] at hA
    rw [hb q] at hB
    exact ⟨(mul_eq_zero.mp hA).resolve_left h3.2.1,
      (mul_eq_zero.mp hB).resolve_left h3.2.2.1⟩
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
    obtain ⟨ha,hb⟩ := hzero E.U E.V E.kernel h0 h2 h3
    exact ⟨ha,hb,reconstruct_quotient_forces_L A B h hq hAB E.U E.V E.kernel
      h0 h2 h3 E.normalized hf0 hf3⟩
  · have h0 : Off10 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact False.elim (h3.1 h3'.1)
      · exact h0
    obtain ⟨ha,hb⟩ := hzero (axisU E.U) (axisV E.V) (axis_kernel E.kernel)
      (axis_off01 h0) (axis_off01 h2) (axis_off10 h3)
    exact ⟨ha,hb,reconstruct_quotient_forces_L A B h hq hAB (axisU E.U) (axisV E.V)
      (axis_kernel E.kernel) (axis_off01 h0) (axis_off01 h2) (axis_off10 h3)
      (axis_projected_norm A B E.U E.V E.normalized)
      (axis_projected_forbidden A B E.U E.V 0 hf0)
      (axis_projected_forbidden A B E.U E.V 3 hf3)⟩


/-- No full endpoint through the source can contain a label active on
the missing fourth row. The forbidden complement axes are actual. -/
theorem no_endpoint_active3 {g d : J} {γ : K} (h : Shape A B g γ)
    (hNo : ¬SerialFlag A B) (hd : A 3 d * B d 3 ≠ 0) :
    ¬ Nonempty (PairEndpoint A B g d) := by
  rintro ⟨E⟩
  have hr0 : (framePair A B g d).Reach 3 0 := by
    constructor
    · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
      simp [h.a0,h.a3,h.b0,h.b3,h.gamma_ne,(mul_ne_zero_iff.mp hd).1,
        (mul_ne_zero_iff.mp hd).2]
    · exact Or.inl (Or.inr hd)
  have hr1 : (framePair A B g d).Reach 3 1 := by
    constructor
    · unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
      simp [h.a1,h.a3,h.b1,h.b3,h.gamma_ne,(mul_ne_zero_iff.mp hd).1,
        (mul_ne_zero_iff.mp hd).2]
    · exact Or.inl (Or.inr hd)
  have hf0 := E.reached_external_forbidden hNo hr1
    (by decide : (0:Fin 4)≠3) (by decide)
  have hf1 := E.reached_external_forbidden hNo hr0
    (by decide : (1:Fin 4)≠3) (by decide)
  have hf2 := E.reached_external_forbidden hNo hr0
    (by decide : (2:Fin 4)≠3) (by decide)
  have hc02 := (E.complementary_tests 3 1 0 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr1.1
  have hc12 := (E.complementary_tests 3 0 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp hr0.1
  rcases forbidden_pair_opposite E.normalized hf0 hf2 hc02 with ⟨h0,h2⟩ | ⟨h0,h2⟩
  · have h1 : Off01 E.U E.V 1 := by
      rcases forbidden_pair_opposite E.normalized hf1 hf2 hc12 with hh|hh
      · exact hh.1
      · exact False.elim (hh.2.1 h2.1)
    have he := congrFun E.kernel.2.2.1 0
    have hn : γ * E.V 2 0 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,
        h0.2.2.1,h1.2.2.1] using he
    exact mul_ne_zero h.gamma_ne h2.2.2.1 hn
  · have h1 : Off10 E.U E.V 1 := by
      rcases forbidden_pair_opposite E.normalized hf1 hf2 hc12 with hh|hh
      · exact False.elim (h2.1 hh.2.1)
      · exact hh.1
    have he := congrFun E.kernel.2.2.1 1
    have hn : γ * E.V 2 1 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,framePair,h.b0,h.b1,h.b2,h.b3,
        h0.2.2.2,h1.2.2.2] using he
    exact mul_ne_zero h.gamma_ne h2.2.2.2 hn

/-- Exact full endpoint for the viable reconstructing case. -/
theorem endpoint_of_reconstruct_and_missing {g q d a : J} {γ : K}
    (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hqA : A 3 q = 0) (hqB : B q 3 = 0)
    (hdL : IsL A d) (hdA : A 3 d = 0)
    (hdB0 : B d 0 = 0) (hdB1 : B d 1 = 0) (hdB2 : B d 2 = 0)
    (hdB3 : B d 3 ≠ 0) (haA3 : A 3 a ≠ 0) (haW : W B a ≠ 0) :
    Nonempty (PairEndpoint A B g a) := by
  have ha : (A.submatrix id ![g,q,a,d]).det =
      A 0 q * y A d * A 3 a := by
    rw [det_four]
    simp [Matrix.submatrix_apply,h.a0,h.a1,h.a2,h.a3,hq.a1,hq.a2,hqA,hdA,y]
    ring
  have hb : (B.submatrix ![g,q,a,d] id).det =
      γ * B q 1 * B d 3 * W B a := by
    rw [det_four]
    simp [Matrix.submatrix_apply,h.b0,h.b1,h.b2,h.b3,hq.b0,hq.b2,hqB,hdB0,hdB1,hdB2,W]
    ring
  have hf : PairedFull A B g q a d :=
    ⟨ha.symm ▸ mul_ne_zero (mul_ne_zero hq.a0 hdL) haA3,
      hb.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero h.gamma_ne hq.b1) hdB3) haW⟩
  exact pairedFull_first_third hf

/-- Exact full endpoint for the nonviable case with fixed slope zero.
The column of p is pure on row 3, while its row has fourth entry zero. -/
theorem endpoint_of_pureR_and_missing {g p d a : J} {γ : K}
    (h : Shape A B g γ) (hp0 : A 0 p = 0) (hp1 : A 1 p = 0)
    (hp2 : A 2 p = 0) (hp3 : A 3 p ≠ 0) (hpB : B p 3 = 0)
    (hpX : X B p ≠ 0) (hdL : IsL A d) (hdA : A 3 d = 0)
    (hdB0 : B d 0 = 0) (hdB1 : B d 1 = 0) (hdB2 : B d 2 = 0)
    (hdB3 : B d 3 ≠ 0) (haY : y A a = 0) (haX : X B a = 0)
    (haA2 : A 2 a ≠ 0) (haW : W B a ≠ 0) :
    Nonempty (PairEndpoint A B g a) := by
  have ha : (A.submatrix id ![g,p,a,d]).det =
      A 3 p * A 2 a * y A d := by
    rw [det_four]
    simp [Matrix.submatrix_apply,h.a0,h.a1,h.a2,h.a3,hp0,hp1,hp2,hdA,y]
    unfold y at haY
    linear_combination A 3 p * A 2 d * (-haY)
  have hb : (B.submatrix ![g,p,a,d] id).det =
      γ * X B p * W B a * B d 3 := by
    rw [det_four]
    simp [Matrix.submatrix_apply,h.b0,h.b1,h.b2,h.b3,hpB,hdB0,hdB1,hdB2,X,W]
    unfold X at haX
    linear_combination γ * B d 3 * (B p 2-B p 0) * (-haX)
  have hf : PairedFull A B g p a d :=
    ⟨ha.symm ▸ mul_ne_zero (mul_ne_zero hp3 haA2) hdL,
      hb.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero h.gamma_ne hpX) haW) hdB3⟩
  exact pairedFull_first_third hf

#print axioms reconstruct_viable_data
#print axioms no_endpoint_active3
#print axioms endpoint_of_reconstruct_and_missing
#print axioms endpoint_of_pureR_and_missing
end SerialFour.Source23
