import SerialFour.ActualClassification

open Matrix
namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Actual transpose duality of all serial prefixes. -/
theorem serialFlag_transpose_iff {L : Type} (A : Matrix (Fin 4) L K)
    (B : Matrix L (Fin 4) K) : SerialFlag B.transpose A.transpose ↔ SerialFlag A B := by
  constructor
  · rintro ⟨r,d,h⟩
    refine ⟨r,d,fun k hk => ?_⟩
    obtain ⟨hb,ha⟩ := h k hk
    change ((B.submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk)).transpose).det ≠ 0 at hb
    change ((A.submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk)).transpose).det ≠ 0 at ha
    rw [Matrix.det_transpose] at ha hb
    exact ⟨ha,hb⟩
  · rintro ⟨r,d,h⟩
    refine ⟨r,d,fun k hk => ?_⟩
    obtain ⟨ha,hb⟩ := h k hk
    refine ⟨?_,?_⟩
    · change ((B.submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk)).transpose).det ≠ 0
      rwa [Matrix.det_transpose]
    · change ((A.submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk)).transpose).det ≠ 0
      rwa [Matrix.det_transpose]

/-- Minimum failure itself is preserved by transposing the two factors;
the universal smaller-frame condition is transported as well. -/
theorem minimum_transpose (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : MinimumFailure B.transpose A.transpose := by
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.transpose_mul,hMin.1,Matrix.transpose_one]
  · intro h
    exact minimum_noFlag A B hMin ((serialFlag_transpose_iff A B).mp
      ((serialFlag_iff_serial4 B.transpose A.transpose).mpr h))
  · intro L _ _ hcard C D hCD
    have hDC : D.transpose*C.transpose=1 := by
      rw [← Matrix.transpose_mul,hCD,Matrix.transpose_one]
    have h := hMin.2.2 L hcard D.transpose C.transpose hDC
    exact (serialFlag_iff_serial4 C D).mp ((serialFlag_transpose_iff C D).mp
      ((serialFlag_iff_serial4 D.transpose C.transpose).mpr h))

#print axioms serialFlag_transpose_iff
#print axioms minimum_transpose
end SerialFour
