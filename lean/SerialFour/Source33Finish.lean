import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33LClosure

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem no_L_W_fixed [CharP K 3] (hMin : MinimumFailure A B)
    {g d p : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0)
    (hd : IsL A d) (hW : W B d≠0) (hpR : IsR B p) (hpZ : Z B p=0)
    (E : PairEndpoint A B g p) : False := by
  have hZ := viable_R_Z_same A B hMin h hSource hd hW hpR hpZ E
  have hN := L_no_N_of_viable_R_Z A B hMin h hSource hZ
  have hPure (e : J) (heL : IsL A e) (heW : W B e≠0) :
      A 0 e=0 ∧ A 1 e=0 ∧ A 2 e=0 ∧ LShapeW A B e := by
    have he := L_W_shape A B hMin h hSource heL heW hpR hpZ E
    have ht := hN e heL
    rw [Matrix.mul_apply,Fin.sum_univ_four,he.b0,he.b1,he.b3,he.a2] at ht
    simp only [zero_mul,zero_add,add_zero] at ht
    have hEq : A 0 e=A 1 e := by
      apply mul_left_cancel₀ he.b2
      linear_combination -ht
    obtain ⟨i,hi⟩ := (minimum_all_no_dense A B hMin e).1
    have heA0 : A 0 e=0 := by
      fin_cases i
      · exact hi
      · exact hEq.trans hi
      · exact hEq.trans (he.a2.symm.trans hi)
      · exact False.elim (he.a3 hi)
    have heA1 := hEq.symm.trans heA0
    exact ⟨heA0,heA1,he.a2.trans heA1,he⟩
  obtain ⟨hd0,hd1,hd2,hdShape⟩ := hPure d hd hW
  have unique (e : J) (heL : IsL A e) (heW : W B e≠0) : e=d := by
    obtain ⟨he0,he1,he2,heShape⟩ := hPure e heL heW
    let c := (A 3 e*B e 2)/(A 3 d*B d 2)
    apply minimum_proportional_eq A B hMin c
    ext i j
    change A i e*B e j=c*(A i d*B d j)
    fin_cases i <;> fin_cases j <;>
      simp [hd0,hd1,hd2,he0,he1,he2,hdShape.b0,hdShape.b1,hdShape.b3,
        heShape.b0,heShape.b1,heShape.b3,c] <;> field_simp [hdShape.a3,hdShape.b2] <;> ring
  have hh := sum_y_col A B hMin.1 2
  simp [Matrix.one_apply] at hh
  rw [Finset.sum_eq_single d] at hh
  · exact mul_ne_zero hd hW hh
  · intro e _ he
    by_contra hn
    obtain ⟨heL,heW⟩ := mul_ne_zero_iff.mp hn
    exact he (unique e heL heW)
  · simp

theorem no_L_W [CharP K 3] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0) :
    ∀ d,IsL A d → W B d=0 := by
  intro d hd
  by_contra hn
  obtain ⟨f,hfA,hfB,hgf⟩ := minimum_bilateral_usable A B hMin g
  obtain ⟨i,hi⟩ := full_basis_R_exists A B h f hfB
  let p := f i
  have hpR : IsR B p := hi
  obtain ⟨E⟩ := pairEndpoint_of_range A B f hfA hfB (R_ne_g A B h hpR) hgf ⟨i,rfl⟩
  by_cases hZ : Z B p=0
  · exact no_L_W_fixed A B hMin h hSource hd hn hpR hZ E
  · have hp := viable_R_pure A B hMin h hpR hSource E
    have hc := pureR_L_cycle A B hMin h hp hd hn hpR
    have hAlt : B p 3+B p 1=0 := by
      by_contra hAlt
      have h1 := (hc.2.2.2 hAlt).2
      have h0 := (hc.2.2.1 hZ).2
      have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
        ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
      have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
      unfold Z at h0
      unfold X at hx
      apply hn
      unfold W
      linear_combination hx+h0-h1
    have hpZ' : Z (mirrorB B) p=0 := by simp [Z,mirrorB3,mirrorB0]; linear_combination -hAlt
    have hpR' : IsR (mirrorB B) p := by simpa [IsR] using hpR
    have hd' : IsL (mirrorA A) d := by simpa [IsL] using hd
    have hW' : W (mirrorB B) d≠0 := by simpa using hn
    exact no_L_W_fixed (mirrorA A) (mirrorB B) (mirror_min A B hMin)
      (mirror_shape A B h) (mirror_source A B hSource) hd' hW' hpR' hpZ' (mirrorEndpoint A B E)

/-- Complete normalized O33 source exclusion, with all TypeS, TypeK,
overlapping near-tight cuts and final source closure established. -/
theorem minimum_shape33_not_source [CharP K 3] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0) : False := by
  have hW := no_L_W A B hMin h hSource
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  obtain ⟨p,hpR,hp0⟩ := R_reconstruct A B h hMin.1 0 (by rw [h.a0]; exact one_ne_zero)
  have hp3 := R_offS_A3 A B hMin h hSource hpR (Or.inl hp0)
  have hpy := (L_R_disjoint A B h hgPair p).resolve_right hpR
  apply closed_L_contradiction A B hMin h
  intro d hd
  refine ⟨hW d hd,?_⟩
  by_contra hz
  have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
  have hc : (B*A) d p≠0 := by
    rw [adapted_gram A B,hx,hpy,hW d hd]
    simp [v,hz,hp3]
  have ht := L_R_cycle A B h hgPair hd hpR hc
  obtain ⟨q,h4⟩ := tripleEndpoint_exists A B hMin.1 ht
  obtain ⟨E⟩ := pairedFull_first_third h4
  exact (R_offS_absent A B hMin h hSource hpR (Or.inl hp0)).false E

#print axioms no_L_W
#print axioms minimum_shape33_not_source

end SerialFour.Source33
