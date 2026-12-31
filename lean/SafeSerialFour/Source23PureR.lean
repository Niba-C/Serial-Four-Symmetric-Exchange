import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Viable
import SafeSerialFour.RowChart
import SafeSerialFour.BilateralUsable

open Matrix
namespace SafeSerialFour.Source23

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- A viable R donor with nonzero A1 is the mirrored branch of the same
reconstructed quotient, not an unproved use of transpose. The row chart
exchanges rows 0 and 1 and changes both factors on row 2 by sign. -/
theorem mirror_reconstruct_not_viable [SafeCharFour K]
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0)
    (hqR : IsR B q) (hqA1 : A 1 q ≠ 0) :
    ¬ Nonempty (PairEndpoint A B g q) := by
  have hI := R_inactive A B h hSource hqR
  have hqB1 : B q 1 = 0 := (mul_eq_zero.mp (hI 1)).resolve_left hqA1
  have hqB0 : B q 0 ≠ 0 := by simpa [IsR,X,hqB1] using hqR
  have hqA0 : A 0 q = 0 := (mul_eq_zero.mp (hI 0)).resolve_right hqB0
  have hqY : y A q = 0 := (L_R_disjoint A B h hPair q).resolve_right hqR
  have hqA2 : A 2 q = A 1 q := by
    unfold y at hqY
    rw [hqA0,zero_sub] at hqY
    linear_combination hqY
  have hqB2 : B q 2 = 0 :=
    (mul_eq_zero.mp (hI 2)).resolve_left (by rwa [hqA2])
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let w : Fin 4 → K := fun i => if i=2 then -1 else 1
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    by_cases hi : i=2
    · simp [w,hi]
    · simp [w,hi]
  let A' := chartA A e w
  let B' := chartB B e w
  have he0 : e 0 = 1 := by decide
  have he1 : e 1 = 0 := by decide
  have he2 : e 2 = 2 := by decide
  have he3 : e 3 = 3 := by decide
  have h' : Shape A' B' g (-γ) := by
    constructor <;> simp [A',B',w,he0,he1,he2,he3,h.a0,h.a1,h.a2,h.a3,h.b0,h.b1,
      h.b2,h.b3,h.gamma_ne]
  have hq' : ReconstructShape A' B' q := by
    constructor <;> simp [A',B',w,he0,he1,he2,hqA0,hqA1,hqA2,hqB0,hqB1,hqB2]
  have hAB' := chart_identity A B hAB e w hw
  have hGram : B'*A'=B*A := chart_gram A B e w hw
  have hNo' : ¬ SerialFlag A' B' := fun hf => hNo (chartFlag_lifts A B e w hf)
  have hPair' : ∀ d, pairTerm (B'*A') g d = 0 := by rw [hGram]; exact hPair
  have hNN' : ∀ d f, (B'*A') d d ≠ 0 → (B'*A') f f ≠ 0 → pairTerm (B'*A') d f = 0 := by
    rw [hGram]
    exact hNN
  have hSource' : ∀ d, (∃ i, A' i d * B' d i ≠ 0) → (B'*A') d g = 0 := by
    intro d hd
    obtain ⟨i,hi⟩ := hd
    rw [hGram]
    exact hSource d ⟨e i,(chart_active_at_iff A B e w hw i d).mp hi⟩
  have hsparse := chart_no_denseB A B e w hw hNoDenseB
  rintro ⟨E⟩
  exact reconstruct_not_viable A' B' h' hq' hAB' hNo' hPair' hSource' hNN' hsparse
    ⟨chartEndpoint A B e w hw E⟩

/-- Every actual viable R label is a pure column on the fourth
coordinate, with vanishing row factor there. -/
theorem viable_R_pure [SafeCharFour K]
    {g p : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0)
    (hBilateral : ∀ d, ∃ i, A i d ≠ 0)
    (hpR : IsR B p) (E : PairEndpoint A B g p) :
    A 0 p = 0 ∧ A 1 p = 0 ∧ A 2 p = 0 ∧ A 3 p ≠ 0 ∧ B p 3 = 0 := by
  have hpI := R_inactive A B h hSource hpR
  have hy := (L_R_disjoint A B h hPair p).resolve_right hpR
  have ha0 : A 0 p = 0 := by
    by_contra hn
    have hb0 := (mul_eq_zero.mp (hpI 0)).resolve_left hn
    have hb1 : B p 1 ≠ 0 := by simpa [IsR,X,hb0] using hpR
    have ha1 := (mul_eq_zero.mp (hpI 1)).resolve_right hb1
    have ha2 : A 2 p = -A 0 p := by
      unfold y at hy
      rw [ha1,sub_zero] at hy
      linear_combination hy
    have ha2ne : A 2 p ≠ 0 := by rw [ha2]; exact neg_ne_zero.mpr hn
    have hb2 := (mul_eq_zero.mp (hpI 2)).resolve_left ha2ne
    exact reconstruct_not_viable A B h ⟨hn,ha1,ha2,hb0,hb1,hb2⟩ hAB hNo hPair
      hSource hNN hNoDenseB ⟨E⟩
  have ha1 : A 1 p = 0 := by
    by_contra hn
    exact mirror_reconstruct_not_viable A B h hAB hNo hPair hSource hNN hNoDenseB hpR hn ⟨E⟩
  have ha2 : A 2 p = 0 := by simpa [y,ha0,ha1] using hy
  obtain ⟨i,hi⟩ := hBilateral p
  have ha3 : A 3 p ≠ 0 := by
    fin_cases i <;> simp_all
  have hb3 := (mul_eq_zero.mp (hpI 3)).resolve_left ha3
  exact ⟨ha0,ha1,ha2,ha3,hb3⟩

/-- There is an actual viable R label in a common full endpoint through g:
otherwise the sum of the first two row-factor coordinate columns would
annihilate that nonsingular endpoint. -/
theorem exists_viable_R [SafeCharFour K]
    {g : J} {γ : K} (h : Shape A B g γ) (hAB : A*B=1)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0) :
    ∃ p : J, IsR B p ∧ Nonempty (PairEndpoint A B g p) := by
  obtain ⟨f,hA,hB,hg⟩ := gram_bilateral_usable A B hAB hNN g
    ⟨0,by rw [h.a0]; exact one_ne_zero⟩ ⟨0,by rw [h.b0]; exact h.gamma_ne⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, X B (f i) ≠ 0 := by
    by_contra hn
    push_neg at hn
    let z : Fin 4 → K := ![1,1,0,0]
    have hzne : z ≠ 0 := by
      intro hz
      have he := congrFun hz 0
      exact one_ne_zero he
    have hz : (B.submatrix f id).mulVec z = 0 := by
      funext i
      simpa [z,Matrix.mulVec,dotProduct,Fin.sum_univ_four,X] using hn i
    exact hB (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hzne,hz⟩)
  have hne : g ≠ f i := by
    intro he
    apply hi
    rw [← he]
    simp [X,h.b0,h.b1]
  exact ⟨f i,hi,pairEndpoint_of_range A B f hA hB hne hg ⟨i,rfl⟩⟩

#print axioms mirror_reconstruct_not_viable
#print axioms viable_R_pure
#print axioms exists_viable_R

end SafeSerialFour.Source23
