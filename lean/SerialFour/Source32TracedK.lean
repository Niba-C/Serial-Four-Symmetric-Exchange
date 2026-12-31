import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source32NoCycle
import SerialFour.Source32PropertiesCycle
import SerialFour.OverlapRange
import SerialFour.NoPure

open Matrix
namespace SerialFour.Source32

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- The shared three geometric properties, now in either actual branch. -/
theorem minimum_source_properties [CharP K 3]
    (hMin : MinimumFailure A B) {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) :
    SourceProperties A B := by
  have hNo := minimum_noFlag A B hMin
  have hNN := minimum_trace_pair_zero A B hMin
  have hPair := minimum_zero_trace_active_all_pair_zero A B hMin g
    (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  obtain ⟨hA,hB⟩ := minimum_bilateral A B hMin
  by_cases hNo3 : NoRegularCross A B
  · exact properties_of_no_cycle A B h hMin.1 hNo hPair hSource hNN
      (minimum_actual_partner_gate A B hMin) hA hB hNo3
  · unfold NoRegularCross at hNo3
    push_neg at hNo3
    obtain ⟨a,b,ha,hb,hab⟩ := hNo3
    exact properties_of_cycle A B h hMin.1 hNo hPair hSource a b ha hb
      (by rw [L_R_regular_cross A B h hPair ha hb]; exact hab)

/-- Shape of a hypothetical traced donor active at the source's A-only
extra coordinate (row 2). -/
structure TracedK (d : J) : Prop where
  N : (B*A) d d ≠ 0
  neutral : IsNeutral A B d
  a0 : A 0 d = 0
  a1 : A 1 d = 0
  a2 : A 2 d ≠ 0
  a3 : A 3 d ≠ 0
  b2 : B d 2 ≠ 0
  b3 : B d 3 = 0

theorem tracedK_shape [CharP K 3] (hMin : MinimumFailure A B)
    {g d : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hProp : SourceProperties A B)
    (hdN : (B*A) d d ≠ 0) (hdAct : A 2 d * B d 2 ≠ 0) :
    TracedK A B d := by
  have hNN := minimum_trace_pair_zero A B hMin
  obtain ⟨hdA2,hdB2⟩ := mul_ne_zero_iff.mp hdAct
  have hdX : X B d = 0 := by
    by_contra hn
    exact hdAct (R_inactive A B h hSource hn 2)
  have hdy : y A d = 0 := by
    by_contra hn
    exact hdB2 (hProp.L_B2_zero d hn)
  have hdNeu : IsNeutral A B d := ⟨hdy,hdX⟩
  obtain ⟨a,ha,haN⟩ := L_traced_exists A B h hMin.1 hPair hProp
  have hdA3 := (L_neutral_cross A B h hPair hNN hProp ha haN hdNeu hdN).2
  have hEq : A 1 d = A 0 d := (sub_eq_zero.mp hdy).symm
  have hdA0 : A 0 d = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin d hdN).1
    fin_cases i <;> simp_all
  have hdA1 := hEq.trans hdA0
  have hdB3 : B d 3 = 0 := by
    by_contra hn
    obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin
      d hdN (r:=2) (s:=3) (by decide) hdAct (mul_ne_zero hdA3 hn)
    obtain ⟨i,j,_,hi2,hi3,_,_,hiA,_,_,_,_,_,_,_,_⟩ := hp.witness
    fin_cases i <;> simp_all
  exact ⟨hdN,hdNeu,hdA0,hdA1,hdA2,hdA3,hdB2,hdB3⟩

/-- Any actual pair g,d that reaches both rows 0,2 and 1,2 forces A3d=0:
the three complementary ext axes have two same and one opposite type. -/
theorem star_kernel_missing {g d : J} {γ : K} (h : Shape A B g γ)
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g d).Kernel U V)
    (h0 : Off01 U V 0) (h1 : Off01 U V 1) (h3 : Off10 U V 3) :
    A 3 d = 0 := by
  have hU12 : U 1 2 = 0 := by
    have he := congrFun hk.1 1
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,h.a0,h.a1,h.a2,h.a3,
      h0.2.1,h1.2.1] using he
  have he := congrFun hk.2.1 1
  have hh : U 1 3 * A 3 d = 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,framePair,hU12,h0.2.1,h1.2.1] using he
  exact (mul_eq_zero.mp hh).resolve_left h3.2.1

theorem star_missing [CharP K 3] {g d : J} {γ : K} (h : Shape A B g γ)
    (hNo : ¬SerialFlag A B) (E : PairEndpoint A B g d)
    (hr02 : (framePair A B g d).Reach 0 2)
    (hr12 : (framePair A B g d).Reach 1 2) : A 3 d = 0 := by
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
    exact star_kernel_missing A B h E.U E.V E.kernel h0 h1 h3
  · have h0 : Off10 E.U E.V 0 := by
      rcases hh03 with ⟨h0,h3'⟩ | ⟨h0,h3'⟩
      · exact False.elim (h3.1 h3'.1)
      · exact h0
    exact star_kernel_missing A B h (PairData.axisU E.U) (PairData.axisV E.V)
      (PairData.axis_kernel E.kernel) (PairData.axis_off01 h0)
      (PairData.axis_off01 h1) (PairData.axis_off10 h3)

/-- A hypothetical traced donor active at k cannot co-occur with the
source in any actual full common basis. -/
theorem tracedK_absent [CharP K 3] {g d : J} {γ : K}
    (h : Shape A B g γ) (hd : TracedK A B d)
    (hNo : ¬SerialFlag A B) : ¬ Nonempty (PairEndpoint A B g d) := by
  rintro ⟨E⟩
  have hr02 : (framePair A B g d).Reach 0 2 := by
    constructor
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
        h.a0,h.a2,h.b0,h.b2,hd.a0,hd.a2,hd.b2,h.gamma_ne]
    · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a0,h.b0,h.gamma_ne]))
  have hr12 : (framePair A B g d).Reach 1 2 := by
    constructor
    · simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
        h.a1,h.a2,h.b1,h.b2,hd.a1,hd.a2,hd.b2,h.gamma_ne]
    · exact Or.inl (Or.inl (by simp [PairData.alpha,framePair,h.a1,h.b1,h.gamma_ne]))
  exact hd.a3 (star_missing A B h hNo E hr02 hr12)

#print axioms minimum_source_properties
#print axioms tracedK_shape
#print axioms star_missing
#print axioms tracedK_absent

end SerialFour.Source32
