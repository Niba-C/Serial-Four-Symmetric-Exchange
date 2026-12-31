import SafeSerialFour.SafeCharFour
import SafeSerialFour.NormalizedFullCut
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N]

abbrev SplitLabels (R N : Type) := (R ⊕ N) ⊕ Unit

def refLabel (r : R) : SplitLabels R N := Sum.inl (Sum.inl r)
def otherLabel (n : N) : SplitLabels R N := Sum.inl (Sum.inr n)

def rawPaired (A : Matrix R (SplitLabels R N) K)
    (B : Matrix (SplitLabels R N) R K) (f : R ↪ SplitLabels R N) : Prop :=
  (A.submatrix id f).det ≠ 0 ∧ (B.submatrix f id).det ≠ 0

/-- No paired basis through a bilateral external label implies a proper
rank-tight partition of the original split-label matrices. The temporary
chart normalization is removed by invertible multiplication on each side. -/
theorem raw_forbidden_rank_cut
    (A : Matrix R (SplitLabels R N) K) (B : Matrix (SplitLabels R N) R K)
    (hA : (A.submatrix id (refLabel (N := N))).det ≠ 0)
    (hB : (B.submatrix (refLabel (N := N)) id).det ≠ 0)
    (hNo : ∀ f : R ↪ SplitLabels R N, UsesExternal () f → ¬ rawPaired A B f)
    (ha : ∃ i, A i (Sum.inr ()) ≠ 0) (hb : ∃ j, B (Sum.inr ()) j ≠ 0) :
    ∃ S : Finset (SplitLabels R N),
      0 < (columnBlock A S).rank ∧
      0 < (rowBlock B (Finset.univ \ S)).rank ∧
      (columnBlock A S).rank + (rowBlock B (Finset.univ \ S)).rank =
        Fintype.card R := by
  classical
  let C := A.submatrix id (refLabel (N := N))
  let D := B.submatrix (refLabel (N := N)) id
  let A₀ := C⁻¹ * A
  let B₀ := B * D⁻¹
  have hC : A₀.submatrix id (refLabel (N := N)) = 1 := by
    rw [show A₀.submatrix id (refLabel (N := N)) = C⁻¹ * C from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
    exact Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hA)
  have hD : B₀.submatrix (refLabel (N := N)) id = 1 := by
    rw [show B₀.submatrix (refLabel (N := N)) id = D * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
    exact Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hB)
  let a : Matrix R N K := A₀.submatrix id otherLabel
  let b : Matrix N R K := B₀.submatrix otherLabel id
  let u : Matrix R Unit K := A₀.submatrix id Sum.inr
  let v : Matrix Unit R K := B₀.submatrix Sum.inr id
  have hfA : fullA a u = A₀ := by
    ext i d
    rcases d with (r | n) | e
    · exact (congrArg (fun M : Matrix R R K => M i r) hC).symm
    · rfl
    · rfl
  have hfB : fullB b v = B₀ := by
    ext d i
    rcases d with (r | n) | e
    · exact (congrArg (fun M : Matrix R R K => M r i) hD).symm
    · rfl
    · rfl
  have hNo₀ : ∀ f : R ↪ SplitLabels R N, UsesExternal () f →
      ¬ CommonBasis a b u v f := by
    intro f hf hcon
    apply hNo f hf
    obtain ⟨hx,hy⟩ := hcon
    rw [hfA, show A₀.submatrix id f = C⁻¹ * A.submatrix id f from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.det_mul] at hx
    rw [hfB, show B₀.submatrix f id = B.submatrix f id * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.det_mul] at hy
    exact ⟨fun h => hx (by rw [h,mul_zero]),fun h => hy (by rw [h,zero_mul])⟩
  have hRestoreA : C * A₀ = A := by
    change C * (C⁻¹ * A) = A
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mul]
  have hRestoreB : B₀ * D = B := by
    change B * D⁻¹ * D = B
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hB),
      Matrix.mul_one]
  have hu : ∃ i, u i () ≠ 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨i,hi⟩ := ha
    apply hi
    rw [← hRestoreA,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    change C i j * u j () = 0
    simp [hn j]
  have hv : ∃ i, v () i ≠ 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨i,hi⟩ := hb
    apply hi
    rw [← hRestoreB,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    change v () j * D j i = 0
    simp [hn j]
  obtain ⟨S,hx,hy,hr⟩ := normalized_full_rank_cut a b u v hNo₀ hu hv
  rw [hfA] at hx
  rw [hfB] at hy
  rw [hfA,hfB] at hr
  have hcol : (columnBlock A₀ S).rank = (columnBlock A S).rank := by
    rw [show columnBlock A₀ S = C⁻¹ * columnBlock A S from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (Matrix.isUnit_nonsing_inv_det C (isUnit_iff_ne_zero.mpr hA))
  have hrow : (rowBlock B₀ (Finset.univ \ S)).rank =
      (rowBlock B (Finset.univ \ S)).rank := by
    rw [show rowBlock B₀ (Finset.univ \ S) = rowBlock B (Finset.univ \ S) * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
    exact Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_nonsing_inv_det D (isUnit_iff_ne_zero.mpr hB))
  rw [hcol] at hx hr
  rw [hrow] at hy hr
  exact ⟨S,hx,hy,hr⟩

/-- Conditional on the actual nonzero-trace pair identities, any bilateral
external label can be included in a full common basis. This formulation
has explicit split labels and a nonsingular reference common basis. -/
theorem split_gram_bilateral_usable [SafeCharFour K]
    (A : Matrix (Fin 4) (SplitLabels (Fin 4) N) K)
    (B : Matrix (SplitLabels (Fin 4) N) (Fin 4) K)
    (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0)
    (hA : (A.submatrix id (refLabel (N := N))).det ≠ 0)
    (hB : (B.submatrix (refLabel (N := N)) id).det ≠ 0)
    (ha : ∃ i, A i (Sum.inr ()) ≠ 0) (hb : ∃ j, B (Sum.inr ()) j ≠ 0) :
    ∃ f : Fin 4 ↪ SplitLabels (Fin 4) N, UsesExternal () f ∧ rawPaired A B f := by
  classical
  by_contra hn
  have hNo : ∀ f : Fin 4 ↪ SplitLabels (Fin 4) N,
      UsesExternal () f → ¬ rawPaired A B f := by
    intro f hf hP
    exact hn ⟨f,hf,hP⟩
  obtain ⟨S,hPosA,hPosB,hRank⟩ := raw_forbidden_rank_cut A B hA hB hNo ha hb
  have hRank' : (columnBlock A S).rank + (rowBlock B (Finset.univ \ S)).rank = 4 := by
    simpa using hRank
  rcases gram_tight_cut_trivial A B hAB hPair S hRank' with h | h
  · rw [h,Matrix.rank_zero] at hPosA
    omega
  · rw [h,Matrix.rank_zero] at hPosB
    omega

#print axioms raw_forbidden_rank_cut
#print axioms split_gram_bilateral_usable

end SafeSerialFour
