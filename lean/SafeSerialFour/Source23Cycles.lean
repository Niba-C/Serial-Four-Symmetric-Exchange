import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23PureR
import SafeSerialFour.TripleEndpoint

open Matrix
namespace SafeSerialFour.Source23
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure PureR (p : J) : Prop where
  a0 : A 0 p = 0
  a1 : A 1 p = 0
  a2 : A 2 p = 0
  a3 : A 3 p ≠ 0
  b3 : B p 3 = 0
  rNe : X B p ≠ 0

/-- Every L→R crossing creates the nonzero three-cycle determinant.
This uses the actual trace-zero source atom and L/R separation, so
all other determinant terms really vanish. -/
theorem L_R_cycle [SafeCharFour K] {g d p : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ q, pairTerm (B*A) g q = 0)
    (hd : IsL A d) (hp : IsR B p) (hc : (B*A) d p ≠ 0) :
    tripleTerm (B*A) g d p ≠ 0 := by
  have hXd := (L_R_disjoint A B h hPair d).resolve_left hd
  have hyp := (L_R_disjoint A B h hPair p).resolve_right hp
  unfold tripleTerm
  rw [shape_trace A B h,forward_cross A B h d,backward_cross A B h d,
    forward_cross A B h p,backward_cross A B h p,hXd,hyp]
  simp
  exact ⟨⟨⟨h.gamma_ne,hd⟩,hc⟩,hp⟩

/-- An absent reconstructing q forces the last cross equation used in the
second V4 branch. -/
theorem reconstruct_absent_cross [SafeCharFour K] {g q : J} {γ : K}
    (h : Shape A B g γ) (hq : ReconstructShape A B q)
    (hAB : A*B=1) (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hAbsent : ¬ Nonempty (PairEndpoint A B g q)) :
    ∀ d, IsL A d → W B d * u A q + Z B d * v A q = 0 := by
  have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1]
  have hqy := (L_R_disjoint A B h hPair q).resolve_right hqR
  intro d hd
  have hdX := (L_R_disjoint A B h hPair d).resolve_left hd
  by_contra hn
  have hc : (B*A) d q ≠ 0 := by
    rw [gram_adapted A B,hdX,hqy]
    simpa using hn
  obtain ⟨e,hFull⟩ := tripleEndpoint_exists A B hAB (L_R_cycle A B h hPair hd hqR hc)
  exact hAbsent (pairedFull_first_third hFull)

/-- Three simple actual paired-minor tests for a pure incoming R label.
All calculations retain the source atom's nonzero γ. -/
theorem pairedTriple013 {g d p : J} {γ : K} (h : Shape A B g γ)
    (hp : PureR A B p) (hZ : Z B d ≠ 0) (hDiff : A 0 d ≠ A 1 d) :
    PairedTriple A B 0 1 3 g d p := by
  have ha : (A.submatrix (![0,1,3] : Fin 3 → Fin 4) ![g,d,p]).det =
      (A 0 d - A 1 d) * (-A 3 p) := by
    rw [Matrix.det_fin_three]
    simp [h.a0,h.a1,h.a3,hp.a0,hp.a1]
    ring
  have hb : (B.submatrix (![g,d,p] : Fin 3 → J) ![0,1,3]).det =
      -(γ * Z B d * X B p) := by
    rw [Matrix.det_fin_three]
    simp [h.b0,h.b1,h.b3,hp.b3,X,Z]
    ring
  exact ⟨ha.symm ▸ mul_ne_zero (sub_ne_zero.mpr hDiff) (neg_ne_zero.mpr hp.a3),
    hb.symm ▸ neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.gamma_ne hZ) hp.rNe)⟩

theorem pairedTriple023 {g d p : J} {γ : K} (h : Shape A B g γ)
    (hp : PureR A B p) (hZ : Z B d ≠ 0) (hu : u A d ≠ 0)
    (hW : W B p ≠ 0) : PairedTriple A B 0 2 3 g d p := by
  have ha : (A.submatrix (![0,2,3] : Fin 3 → Fin 4) ![g,d,p]).det =
      u A d * A 3 p := by
    rw [Matrix.det_fin_three]
    simp [h.a0,h.a2,h.a3,hp.a0,hp.a2,u]
  have hb : (B.submatrix (![g,d,p] : Fin 3 → J) ![0,2,3]).det =
      -(γ * Z B d * W B p) := by
    rw [Matrix.det_fin_three]
    simp [h.b0,h.b2,h.b3,hp.b3,W,Z]
    ring
  exact ⟨ha.symm ▸ mul_ne_zero hu hp.a3,
    hb.symm ▸ neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.gamma_ne hZ) hW)⟩

theorem pairedTriple123 {g d p : J} {γ : K} (h : Shape A B g γ)
    (hp : PureR A B p) (hZ : Z B d ≠ 0) (hu : u A d ≠ 0)
    (hWX : W B p + X B p ≠ 0) : PairedTriple A B 1 2 3 g d p := by
  have ha : (A.submatrix (![1,2,3] : Fin 3 → Fin 4) ![g,d,p]).det =
      u A d * A 3 p := by
    rw [Matrix.det_fin_three]
    simp [h.a1,h.a2,h.a3,hp.a1,hp.a2,u]
  have hb : (B.submatrix (![g,d,p] : Fin 3 → J) ![1,2,3]).det =
      γ * Z B d * (W B p + X B p) := by
    rw [Matrix.det_fin_three]
    simp [h.b1,h.b2,h.b3,hp.b3,W,X,Z]
    ring
  exact ⟨ha.symm ▸ mul_ne_zero hu hp.a3,
    hb.symm ▸ mul_ne_zero (mul_ne_zero h.gamma_ne hZ) hWX⟩

/-- Swapping the last two row positions retains the actual paired triple. -/
theorem pairedTriple_tail_swap [SafeCharFour K]
    {i j k : Fin 4} {g d p : J} (ht : PairedTriple A B i j k g d p) :
    PairedTriple A B i k j g d p := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha : (A.submatrix ![i,j,k] ![g,d,p]).submatrix e id = A.submatrix ![i,k,j] ![g,d,p] := by
    ext r c
    fin_cases r <;> rfl
  have hb : (B.submatrix ![g,d,p] ![i,j,k]).submatrix id e = B.submatrix ![g,d,p] ![i,k,j] := by
    ext r c
    fin_cases c <;> rfl
  exact ⟨ha ▸ (row_perm_det_ne_zero _ e).mpr ht.1,
    hb ▸ (col_perm_det_ne_zero _ e).mpr ht.2⟩

theorem pairWeight03 {g d : J} {γ : K} (h : Shape A B g γ) :
    (framePair A B g d).pairWeight 0 3 = v A d * (γ * Z B d) := by
  simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
    h.a0,h.a3,h.b0,h.b3,v,Z]

theorem pairWeight13 {g d : J} {γ : K} (h : Shape A B g γ) :
    (framePair A B g d).pairWeight 1 3 = v A d * (-γ * Z B d) := by
  simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
    h.a1,h.a3,h.b1,h.b3,v,Z]

theorem pairWeight02 {g d : J} {γ : K} (h : Shape A B g γ) :
    (framePair A B g d).pairWeight 0 2 = u A d * (γ * W B d) := by
  simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
    h.a0,h.a2,h.b0,h.b2,u,W]
  ring <;> simp

theorem pairWeight12 {g d : J} {γ : K} (h : Shape A B g γ) (hX : X B d = 0) :
    (framePair A B g d).pairWeight 1 2 = u A d * (-γ * W B d) := by
  have he : B d 1 = -B d 0 := by unfold X at hX; linear_combination hX
  simp [PairData.pairWeight,PairData.minorA,PairData.minorB,framePair,
    h.a1,h.a2,h.b1,h.b2,he,u,W]
  ring

/-- The actual triple-prefix implication in the corrected A2/B3 source
argument: a pure viable R atom and any L with Z≠0 give a full actual
endpoint, and any forbidden second pivot completes a literal serial flag.
Thus v=0 and uW=0, without assuming any determinant cancellations. -/
theorem L_serial_constraints [SafeCharFour K] {g p : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hNo : ¬SerialFlag A B)
    (hPair : ∀ q, pairTerm (B*A) g q = 0)
    (hp : PureR A B p) :
    ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0 := by
  intro d hd hZ
  have hdX := (L_R_disjoint A B h hPair d).resolve_left hd
  have hc : (B*A) d p ≠ 0 := by
    rw [gram_adapted A B]
    simp [x,y,u,v,hp.a0,hp.a1,hp.a2,mul_ne_zero hZ hp.a3,hZ,hp.a3]
  obtain ⟨q,hFull⟩ := tripleEndpoint_exists A B hAB (L_R_cycle A B h hPair hd hp.rNe hc)
  have hg0 : A 0 g * B g 0 ≠ 0 := by simp [h.a0,h.b0,h.gamma_ne]
  have hg1 : A 1 g * B g 1 ≠ 0 := by simp [h.a1,h.b1,h.gamma_ne]
  have hvDiff (hDiff : A 0 d ≠ A 1 d) : v A d = 0 := by
    by_contra hv
    apply hNo
    exact serialFlag_of_chain4 (i:=0) (j:=3) (k:=1) (l:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hg0 (by rw [pairWeight03 A B h]; exact mul_ne_zero hv (mul_ne_zero h.gamma_ne hZ))
      (pairedTriple_tail_swap A B (pairedTriple013 A B h hp hZ hDiff)) hFull
  by_cases hu : u A d = 0
  · have hDiff : A 0 d ≠ A 1 d := by
      intro he
      exact hd (by unfold y; rw [he,show A 2 d = 0 from hu,sub_self,add_zero])
    exact ⟨hvDiff hDiff,by simp [hu]⟩
  · by_cases hW : W B p = 0
    · have hWX : W B p + X B p ≠ 0 := by simpa [hW] using hp.rNe
      have h3 := pairedTriple123 A B h hp hZ hu hWX
      constructor
      · by_contra hv
        apply hNo
        exact serialFlag_of_chain4 (i:=1) (j:=3) (k:=2) (l:=0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hg1 (by
            rw [pairWeight13 A B h]
            exact mul_ne_zero hv (mul_ne_zero (neg_ne_zero.mpr h.gamma_ne) hZ))
          (pairedTriple_tail_swap A B h3) hFull
      · by_contra huW
        apply hNo
        exact serialFlag_of_chain4 (i:=1) (j:=2) (k:=3) (l:=0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hg1 (by
            rw [pairWeight12 A B h hdX]
            exact mul_ne_zero hu (mul_ne_zero (neg_ne_zero.mpr h.gamma_ne) (mul_ne_zero_iff.mp huW).2))
          h3 hFull
    · have h3 := pairedTriple023 A B h hp hZ hu hW
      constructor
      · by_contra hv
        apply hNo
        exact serialFlag_of_chain4 (i:=0) (j:=3) (k:=2) (l:=1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hg0 (by rw [pairWeight03 A B h]; exact mul_ne_zero hv (mul_ne_zero h.gamma_ne hZ))
          (pairedTriple_tail_swap A B h3) hFull
      · by_contra huW
        apply hNo
        exact serialFlag_of_chain4 (i:=0) (j:=2) (k:=3) (l:=1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          hg0 (by
            rw [pairWeight02 A B h]
            exact mul_ne_zero hu (mul_ne_zero h.gamma_ne (mul_ne_zero_iff.mp huW).2)) h3 hFull

#print axioms L_R_cycle
#print axioms reconstruct_absent_cross
#print axioms pairedTriple013
#print axioms pairedTriple023
#print axioms pairedTriple123
#print axioms L_serial_constraints

end SafeSerialFour.Source23
