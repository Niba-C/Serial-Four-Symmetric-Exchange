import SerialFour.Source23Cycles
import SerialFour.CharThreeSource23Inactive

open Matrix
open scoped BigOperators
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem TracedL.B_nonzero {d : J} (D : TracedL A B d) {i : Fin 4}
    (hi : i ≠ 3) : B d i ≠ 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := TracedL.rows A B D
  fin_cases i <;> simp_all [D.Yne]

/-- A nonzero fixed slope makes every inactive L donor have support
only on the first two column coordinates and the last two row coordinates. -/
theorem nonzero_slope_support {c : K} (hc : c ≠ 0)
    {d : J} (D : InactiveL A B d) (hSlope : W B d = c * Z B d) :
    A 2 d = 0 ∧ A 3 d = 0 ∧ B d 0 = 0 ∧ B d 1 = 0 ∧
      B d 2 = c * B d 3 ∧ B d 2 ≠ 0 ∧ B d 3 ≠ 0 := by
  obtain ⟨hb0,hb1,hb2,hb3⟩ := InactiveL.rows A B D
  have hWne : W B d ≠ 0 := hSlope.symm ▸ mul_ne_zero hc D.zne
  exact ⟨(mul_eq_zero.mp D.uW0).resolve_right hWne,D.v0,hb0,hb1,
    hb2.trans hSlope,hb2.symm ▸ hWne,hb3⟩

/-- If a traced L donor is centered at row 2, a nonzero-slope inactive
partner violates the actual senior support alternative. -/
theorem center_two_no_slope_partner (hMin : MinimumFailure A B)
    {n d : J} (hAct : A 2 n * B n 2 ≠ 0)
    (hA0 : A 0 n = 0) (hA1 : A 1 n = 0)
    (hT : pairTerm (B*A) n d ≠ 0) (hB2 : B d 2 ≠ 0) : False := by
  obtain ⟨j,H⟩ := center_column_partner A B hMin hAct hT hB2
  by_cases hj0 : j = 0
  · exact (H.gRest 1 (by decide) (by rw [hj0]; decide)).1 hA1
  · exact (H.gRest 0 (by decide) (Ne.symm hj0)).1 hA0

/-- A nonzero-slope inactive L donor is a partner of any traced L
center in the first two rows and its column vanishes at that center. -/
theorem nonzero_slope_partner_center_zero (hMin : MinimumFailure A B)
    {n d : J} {i : Fin 4} (hi3 : i ≠ 3) (hi2 : i ≠ 2)
    (N : TracedL A B n) (hnN : (B*A) n n ≠ 0)
    (hAct : A i n * B n i ≠ 0) (hA3 : A 3 n ≠ 0)
    (hA2 : A 2 n = 0) {c : K} (hc : c ≠ 0)
    (D : InactiveL A B d) (hSlope : W B d = c * Z B d) :
    pairTerm (B*A) n d ≠ 0 ∧ A i d = 0 := by
  obtain ⟨hdA2,hdA3,hdB0,hdB1,hdB2,hdB2ne,hdB3⟩ :=
    nonzero_slope_support A B hc D hSlope
  have ht : (B*A) d d = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_comm,D.inactive]
  have hnd : (B*A) n d = Y B n * y A d := by
    rw [gram_adapted A B,N.Xzero,N.Wzero,N.Zzero]
    ring
  have hdn : (B*A) d n = B d 3 * A 3 n := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,hdB0,hdB1,hA2]
  have hT : pairTerm (B*A) n d ≠ 0 := by
    rw [pairTerm,ht,hnd,hdn,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero N.Yne D.l)
      (mul_ne_zero hdB3 hA3))
  refine ⟨hT,?_⟩
  by_contra hn
  obtain ⟨j,H⟩ := center_row_partner A B hMin hAct hT hn
  have hj : j = 3 := by
    by_contra hj
    exact TracedL.B_nonzero A B N hj H.gAj
  exact hdB2ne (H.dPure 2 (by rw [hj]; decide))

theorem other_four_23 (i j s t k : Fin 4)
    (hij : i≠j) (his : i≠s) (hit : i≠t) (hjs : j≠s) (hjt : j≠t) (hst : s≠t) :
    k=i ∨ k=j ∨ k=s ∨ k=t := by
  obtain ⟨e,h0,h1,h2,h3⟩ := PairData.exists_perm_four i j s t hij his hit hjs hjt hst
  obtain ⟨r,hr⟩ := e.surjective k
  fin_cases r
  · exact Or.inl (hr.symm.trans h0)
  · exact Or.inr (Or.inl (hr.symm.trans h1))
  · exact Or.inr (Or.inr (Or.inl (hr.symm.trans h2)))
  · exact Or.inr (Or.inr (Or.inr (hr.symm.trans h3)))

/-- Two inactive L donors in a nonzero-slope branch with the same
vanishing original center must be the same actual atom label. -/
theorem nonzero_slope_unique (hMin : MinimumFailure A B)
    {d e : J} {i j : Fin 4} (hij : i≠j) (hi2 : i≠2) (hi3 : i≠3)
    (hj2 : j≠2) (hj3 : j≠3) {c : K} (hc : c ≠ 0)
    (D : InactiveL A B d) (E : InactiveL A B e)
    (hD : W B d = c * Z B d) (hE : W B e = c * Z B e)
    (hdi : A i d = 0) (hei : A i e = 0) : e = d := by
  obtain ⟨hd2,hd3,hd0,hd1,hdB2,hdB2ne,hdB3⟩ := nonzero_slope_support A B hc D hD
  obtain ⟨he2,he3,he0,he1,heB2,heB2ne,heB3⟩ := nonzero_slope_support A B hc E hE
  have hdp : ∀ k, k ≠ j → A k d = 0 := by
    intro k hk
    have h := Source23.other_four_23 i j 2 3 k hij hi2 hi3 hj2 hj3 (by decide)
    rcases h with h|h|h|h
    · exact h.symm ▸ hdi
    · exact False.elim (hk h)
    · exact h.symm ▸ hd2
    · exact h.symm ▸ hd3
  have hep : ∀ k, k ≠ j → A k e = 0 := by
    intro k hk
    have h := Source23.other_four_23 i j 2 3 k hij hi2 hi3 hj2 hj3 (by decide)
    rcases h with h|h|h|h
    · exact h.symm ▸ hei
    · exact False.elim (hk h)
    · exact h.symm ▸ he2
    · exact h.symm ▸ he3
  have hdj : A j d ≠ 0 := by
    obtain ⟨k,hk⟩ := (minimum_bilateral A B hMin).1 d
    intro hz
    by_cases h : k=j
    · exact hk (h.symm ▸ hz)
    · exact hk (hdp k h)
  have hej : A j e ≠ 0 := by
    obtain ⟨k,hk⟩ := (minimum_bilateral A B hMin).1 e
    intro hz
    by_cases h : k=j
    · exact hk (h.symm ▸ hz)
    · exact hk (hep k h)
  apply minimum_proportional_eq A B hMin (A j e * B e 3 / (A j d * B d 3))
  ext k l
  change A k e * B e l = (A j e * B e 3 / (A j d * B d 3)) * (A k d * B d l)
  by_cases hk : k = j
  · subst k
    fin_cases l
    · simp [he0,hd0]
    · simp [he1,hd1]
    · change A j e * B e 2 = (A j e * B e 3 / (A j d * B d 3)) * (A j d * B d 2)
      rw [heB2,hdB2]
      field_simp [hdj,hdB3] <;> ring
    · change A j e * B e 3 = (A j e * B e 3 / (A j d * B d 3)) * (A j d * B d 3)
      field_simp [hdj,hdB3] <;> ring
  · rw [hdp k hk,hep k hk]
    simp

/-- The fixed-slope argument in the absent reconstructing branch. -/
theorem serial_trace_contradiction (hMin : MinimumFailure A B) (H : TraceInputs A B)
    {g p q : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hS : ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0)
    (hp : PureR A B p) (hq : u A q ≠ 0)
    (hCross : ∀ d, IsL A d → W B d * u A q + Z B d * v A q = 0) : False := by
  let c := -(v A q / u A q)
  have hSlope (d : J) (hd : IsL A d) : W B d = c * Z B d := by
    have he := hCross d hd
    apply mul_right_cancel₀ hq
    have hcq : c * u A q = -v A q := by
      dsimp [c]
      rw [neg_mul,div_mul_cancel₀ _ hq]
    calc
      W B d * u A q = -(Z B d * v A q) := by linear_combination he
      _ = (c * Z B d) * u A q := by
        rw [mul_assoc,mul_comm (Z B d) (u A q),←mul_assoc,hcq]
        ring
  have hW (d : J) (hd : IsL A d) (hz : Z B d = 0) : W B d = 0 := by rw [hSlope d hd,hz,mul_zero]
  have hL (d : J) (hd : IsL A d) : (B*A) d d = y A d * Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hd
    by_cases hz : Z B d = 0
    · rw [gram_adapted A B,hX,hz,hW d hd hz]; ring
    · obtain ⟨hv,huW⟩ := hS d hd hz
      rw [gram_adapted A B,hX,hv,mul_comm (W B d),huW]; ring
  have hall := all_traced_L A B h hMin.1 hPair hSource hNN hL
    (fun d hd hn => serial_L_Zzero A B H h hPair hS hd hn) hW
  obtain ⟨n,hnL,hnN⟩ := exists_L_traced A B hMin.1 hL
  have N := hall n hnN
  obtain ⟨d,hdT⟩ := H.partner n hnN
  obtain ⟨hdL,hdI⟩ := mixed_is_inactiveL A B hMin hnN N hdT
  have D := inactive_L_data A B hMin h hPair hL hW hS hdL hdI
  by_cases hc : c = 0
  · obtain ⟨hd0,hd1,hd2,hd3⟩ := InactiveL.rows A B D
    have hdB2 : B d 2 = 0 := by rw [hd2,hSlope d hdL,hc,zero_mul]
    obtain ⟨a,ha,haY,haX,haU,haW⟩ := exists_missing_active A B hMin.1 h hSource hall hS
    exact no_endpoint_active3 A B h (minimum_noFlag A B hMin) ha
      (endpoint_of_pureR_and_missing A B h hp.a0 hp.a1 hp.a2 hp.a3 hp.b3 hp.rNe
        hdL D.v0 hd0 hd1 hdB2 hd3 haY haX haU haW)
  · obtain ⟨i,hi3,hAct,hA3,hA⟩ := traced_L_column A B H hnN N
    have hi2 : i ≠ 2 := by
      intro he
      subst i
      have hb2 := (nonzero_slope_support A B hc D (hSlope d hdL)).2.2.2.2.2.1
      exact center_two_no_slope_partner A B hMin hAct
        (hA 0 (by decide) (by decide)) (hA 1 (by decide) (by decide)) hdT hb2
    have hA2 : A 2 n = 0 := hA 2 hi2.symm (by decide)
    have hD := nonzero_slope_partner_center_zero A B hMin hi3 hi2 N hnN hAct hA3 hA2 hc D
      (hSlope d hdL)
    have hUnique (e : J) (heT : pairTerm (B*A) n e ≠ 0) : e = d := by
      obtain ⟨heL,heI⟩ := mixed_is_inactiveL A B hMin hnN N heT
      have E := inactive_L_data A B hMin h hPair hL hW hS heL heI
      have hE := nonzero_slope_partner_center_zero A B hMin hi3 hi2 N hnN hAct hA3 hA2 hc E
        (hSlope e heL)
      have hex : ∃ j : Fin 4, i≠j ∧ j≠2 ∧ j≠3 := by
        fin_cases i
        · exact ⟨1,by decide,by decide,by decide⟩
        · exact ⟨0,by decide,by decide,by decide⟩
        · exact False.elim (hi2 rfl)
        · exact False.elim (hi3 rfl)
      obtain ⟨j,hij,hj2,hj3⟩ := hex
      exact nonzero_slope_unique A B hMin hij hi2 hi3 hj2 hj3 hc D E
        (hSlope d hdL) (hSlope e heL) hD.2 hE.2
    have hs : (∑ e : J,pairTerm (B*A) n e) = 0 := by
      rw [gram_pairTerm_sum A B hMin.1,CharThree.three_zero,zero_mul]
    rw [Finset.sum_eq_single d] at hs
    · exact hdT hs
    · intro e _ he
      by_contra heT
      exact he (hUnique e heT)
    · simp

#print axioms serial_trace_contradiction
end SerialFour.Source23
