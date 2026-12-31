import SerialFour.CharThreeSource23Endpoint
import SerialFour.FinalPartner

open Matrix
open scoped BigOperators
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure InactiveL (d : J) : Prop where
  l : IsL A d
  inactive : ∀ i, A i d * B d i = 0
  y0 : Y B d = 0
  x0 : X B d = 0
  zne : Z B d ≠ 0
  v0 : v A d = 0
  uW0 : u A d * W B d = 0

theorem inactive_L_data (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hL : ∀ d, IsL A d → (B*A) d d = y A d * Y B d)
    (hW : ∀ d, IsL A d → Z B d = 0 → W B d = 0)
    (hS : ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0)
    {d : J} (hdL : IsL A d) (hdI : ∀ i, A i d * B d i = 0) :
    InactiveL A B d := by
  have ht : (B*A) d d = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm]
    exact hdI i
  rw [hL d hdL] at ht
  have hY := (mul_eq_zero.mp ht).resolve_left hdL
  have hX := (L_R_disjoint A B h hPair d).resolve_left hdL
  have hZ : Z B d ≠ 0 := by
    intro hz
    have hw := hW d hdL hz
    obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).2 d
    have hb0 : B d 0 = 0 := hY
    have hb1 : B d 1 = 0 := by simpa [X,hb0] using hX
    have hb2 : B d 2 = 0 := by simpa [W,hb0] using hw
    have hb3 : B d 3 = 0 := hz
    fin_cases i <;> simp_all
  exact ⟨hdL,hdI,hY,hX,hZ,(hS d hdL hZ).1,(hS d hdL hZ).2⟩

theorem InactiveL.rows {d : J} (D : InactiveL A B d) :
    B d 0 = 0 ∧ B d 1 = 0 ∧ B d 2 = W B d ∧ B d 3 ≠ 0 := by
  have hb0 : B d 0 = 0 := D.y0
  have hb1 : B d 1 = 0 := by simpa [X,hb0] using D.x0
  exact ⟨hb0,hb1,by simp [W,hb0],D.zne⟩

/-- Every genuine Gram partner of a traced L donor is an inactive L
donor, by the senior active-pair theorem and the literal crossing. -/
theorem mixed_is_inactiveL (hMin : MinimumFailure A B)
    {g d : J} (hN : (B*A) g g ≠ 0) (G : TracedL A B g)
    (hT : pairTerm (B*A) g d ≠ 0) :
    IsL A d ∧ ∀ i, A i d * B d i = 0 := by
  have hdI : ∀ i, A i d * B d i = 0 := by
    intro i
    by_contra hi
    exact hT (senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
      (nonzero_trace_isActive A B hN)
      ⟨i,(mul_ne_zero_iff.mp hi).1,(mul_ne_zero_iff.mp hi).2⟩)
  have ht : (B*A) d d = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm,hdI]
  have he : (B*A) g d = Y B g * y A d := by
    rw [gram_adapted A B,G.Xzero,G.Wzero,G.Zzero]
    ring
  have hdL : IsL A d := by
    intro hz
    apply hT
    unfold pairTerm
    rw [ht,he,hz]
    ring
  exact ⟨hdL,hdI⟩

/-- A label active on row 3 is forced to lie in the neutral class and
has both W and u nonzero. This argument uses the actual total trace
classification, not a spurious nonzero neutral trace mass. -/
theorem exists_missing_active (hAB : A*B=1)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hAll : ∀ d, (B*A) d d ≠ 0 → TracedL A B d)
    (hS : ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0) :
    ∃ a, A 3 a * B a 3 ≠ 0 ∧ y A a = 0 ∧ X B a = 0 ∧
      u A a ≠ 0 ∧ W B a ≠ 0 := by
  have hs : ∑ a : J, A 3 a * B a 3 = 1 := by
    change (A*B) 3 3 = 1
    rw [hAB]
    simp [Matrix.one_apply]
  obtain ⟨a,ha⟩ : ∃ a : J, A 3 a * B a 3 ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haZ : Z B a ≠ 0 := (mul_ne_zero_iff.mp ha).2
  have hav : v A a ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a = 0 := by
    by_contra hn
    exact haZ (hAll a hn).Zzero
  have haY : y A a = 0 := by
    by_contra hn
    exact hav (hS a hn haZ).1
  have haX : X B a = 0 := by
    rw [← backward_cross A B h a]
    exact hSource a ⟨3,ha⟩
  rw [gram_adapted A B,haY,haX] at haN
  have he : W B a * u A a = -(Z B a * v A a) := by linear_combination haN
  have hW : W B a * u A a ≠ 0 := by
    rw [he]
    exact neg_ne_zero.mpr (mul_ne_zero haZ hav)
  exact ⟨a,ha,haY,haX,(mul_ne_zero_iff.mp hW).2,(mul_ne_zero_iff.mp hW).1⟩

/-- The characteristic-three viable reconstructing branch. -/
theorem reconstruct_not_viable (hMin : MinimumFailure A B)
    (H : TraceInputs A B)
    {g q : J} {γ : K} (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0) :
    ¬ Nonempty (PairEndpoint A B g q) := by
  rintro ⟨E⟩
  have hNo := minimum_noFlag A B hMin
  obtain ⟨hqA,hqB,hQ⟩ := reconstruct_viable_data A B h hq hMin.1 hNo E
  have hS (d : J) (hdL : IsL A d) (hZ : Z B d ≠ 0) :
      v A d = 0 ∧ u A d * W B d = 0 := by
    obtain ⟨hW,hvZ⟩ := hQ d hdL
    exact ⟨(mul_eq_zero.mp hvZ).resolve_right hZ,by rw [hW,mul_zero]⟩
  have hL (d : J) (hdL : IsL A d) : (B*A) d d = y A d * Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hdL
    obtain ⟨hW,hvZ⟩ := hQ d hdL
    rw [gram_adapted A B,hX,hW,mul_comm (Z B d),hvZ]
    ring
  have hW (d : J) (hdL : IsL A d) (_ : Z B d = 0) : W B d = 0 := (hQ d hdL).1
  have hall := all_traced_L A B h hMin.1 hPair hSource hNN hL
    (fun d hd ht => viable_L_Zzero A B H h hPair hQ hd ht) hW
  obtain ⟨n,hnL,hnN⟩ := exists_L_traced A B hMin.1 hL
  obtain ⟨d,hdT⟩ := H.partner n hnN
  obtain ⟨hdL,hdI⟩ := mixed_is_inactiveL A B hMin hnN (hall n hnN) hdT
  have D := inactive_L_data A B hMin h hPair hL hW hS hdL hdI
  obtain ⟨hd0,hd1,hd2,hd3⟩ := InactiveL.rows A B D
  have hdB2 : B d 2 = 0 := hd2.trans (hQ d hdL).1
  obtain ⟨a,ha,haY,haX,haU,haW⟩ := exists_missing_active A B hMin.1 h hSource hall hS
  exact no_endpoint_active3 A B h hNo ha
    (endpoint_of_reconstruct_and_missing A B h hq hqA hqB hdL D.v0
       hd0 hd1 hdB2 hd3 (mul_ne_zero_iff.mp ha).1 haW)

#print axioms reconstruct_not_viable
end SerialFour.Source23
