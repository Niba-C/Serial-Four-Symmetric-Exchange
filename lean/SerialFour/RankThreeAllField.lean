import SerialFour.RankThreeDenseFinish

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

private theorem serial2_untranspose
    {A : Matrix (Fin 2) J K} {B : Matrix J (Fin 2) K}
    (h : Serial2 B.transpose A.transpose) : Serial2 A B := by
  obtain ⟨g,d,hc,i,hiA,hiB⟩ := h
  refine ⟨g,d,⟨?_,?_⟩,⟨i,hiB,hiA⟩⟩
  · simpa [detA2,detB2,Matrix.transpose_apply,mul_comm] using hc.2
  · simpa [detA2,detB2,Matrix.transpose_apply,mul_comm] using hc.1

private theorem pivot3_untranspose
    {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
    (h : HasSerialPivot3 B.transpose A.transpose) : HasSerialPivot3 A B := by
  obtain ⟨i,g,ha,hb,hP⟩ := h
  have hA : pivotA B.transpose i g=(pivotB B i g).transpose := by
    ext j d
    simp [pivotA,pivotB,Matrix.transpose_apply,mul_comm]
  have hB : pivotB A.transpose i g=(pivotA A i g).transpose := by
    ext d j
    simp [pivotA,pivotB,Matrix.transpose_apply,mul_comm]
  rw [hA,hB] at hP
  exact ⟨i,g,hb,ha,serial2_untranspose hP⟩

/-- Every rectangular rank-three identity frame over every field has a
serial first pivot and residual serial pair. In characteristic three
the all-zero-trace case is genuinely handled, not eliminated by tr I=3. -/
theorem exists_serial_pivot3_allField
    (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hAB : A*B=1) : HasSerialPivot3 A B := by
  by_contra hNo
  have hTrace := rankThree_trace_zero_of_noPivot A B hAB hNo
  obtain ⟨g,hg⟩ := rankThree_active_at A B hAB 0
  obtain ⟨j,k,G⟩ := tracefree_active_pair A B hAB hTrace hNo 0 g
    (mul_ne_zero_iff.mp hg).1 (mul_ne_zero_iff.mp hg).2
  rcases G.dense_either hAB hTrace hNo with ⟨hAk,hBk⟩|⟨hBk,hAk⟩
  · exact G.dense_row_contradiction hAB hTrace hNo hAk hBk
  · have hAB' : B.transpose*A.transpose=1 := by
      rw [←Matrix.transpose_mul,hAB,Matrix.transpose_one]
    have hNo' : ¬HasSerialPivot3 B.transpose A.transpose :=
      fun h=>hNo (pivot3_untranspose h)
    have hTrace' := rankThree_trace_zero_of_noPivot _ _ hAB' hNo'
    let H : RankThreePair B.transpose A.transpose g 0 j k :=
      ⟨G.ij,G.ik,G.jk,G.bi,G.ai,G.bj,G.aj,
        by simpa [Matrix.transpose_apply,mul_comm] using G.zero,
        by simpa [Matrix.transpose_apply,mul_comm] using G.opp⟩
    exact H.dense_row_contradiction hAB' hTrace' hNo' hBk hAk

/-- Prescribed serial-three theorem for a genuine rectangular identity
frame, over any field, with all three literal nested paired minors. -/
theorem rectangular_serial_three_allField
    (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hAB : A*B=1) : SerialFlag A B :=
  serialFlag_three_of_pivot A B (exists_serial_pivot3_allField A B hAB)

end
end SerialFour

#print axioms SerialFour.exists_serial_pivot3_allField
#print axioms SerialFour.rectangular_serial_three_allField
