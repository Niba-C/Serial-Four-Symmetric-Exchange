import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Main
import SafeSerialFour.SourceO22

open Matrix
namespace SafeSerialFour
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

/-- Actual minimum-failure O22 source exclusion using the verified
global active trace-zero Gram condition, with no added pair assumption. -/
theorem minimum_O22_not_source [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (r s : Fin 4) (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hA : ∀ i, i ≠ r → i ≠ s → A i g = 0)
    (hB : ∀ i, i ≠ r → i ≠ s → B g i = 0)
    (ht : (B*A) g g = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False :=
  O22_not_source A B hMin.1 g r s hrs hr hs hA hB ht
    (minimum_zero_trace_active_all_pair_zero A B hMin g ht ⟨r,hr⟩) hSource

theorem minimum_O22_not_sink [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (r s : Fin 4) (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hA : ∀ i, i ≠ r → i ≠ s → A i g = 0)
    (hB : ∀ i, i ≠ r → i ≠ s → B g i = 0)
    (ht : (B*A) g g = 0)
    (hSink : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) g d = 0) : False := by
  apply minimum_O22_not_source B.transpose A.transpose (minimum_transpose A B hMin) g r s hrs
  · simpa [mul_comm] using hr
  · simpa [mul_comm] using hs
  · exact hB
  · exact hA
  · rw [← Matrix.transpose_mul]
    exact ht
  · intro d hd
    rw [← Matrix.transpose_mul]
    exact hSink d (by simpa [mul_comm] using hd)

/-- Actual transpose completion of the repaired source A2/B3 orientation:
an O atom with A3/B2 cannot be a sink. This is distinct from excluding
an A3/B2 SOURCE, which is handled by a different argument. -/
theorem minimum_O32_not_sink [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (g : J) (r s k l : Fin 4)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hrA : A r g ≠ 0) (hsA : A s g ≠ 0) (hkA : A k g ≠ 0) (hlA : A l g = 0)
    (hrB : B g r ≠ 0) (hsB : B g s ≠ 0) (hkB : B g k = 0) (hlB : B g l = 0)
    (hTrace : (B*A) g g = 0)
    (hSink : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) g d = 0) : False := by
  apply Source23.minimum_O23_not_source B.transpose A.transpose
    (minimum_transpose A B hMin) g r s k l hrs hrk hrl hsk hsl hkl
    hrB hsB hkB hlB hrA hsA hkA hlA
  · rw [← Matrix.transpose_mul]
    exact hTrace
  · intro d hd
    rw [← Matrix.transpose_mul]
    exact hSink d (by simpa [mul_comm] using hd)

#print axioms serialFlag_transpose_iff
#print axioms minimum_transpose
#print axioms minimum_O22_not_source
#print axioms minimum_O22_not_sink
#print axioms minimum_O32_not_sink

end SafeSerialFour
