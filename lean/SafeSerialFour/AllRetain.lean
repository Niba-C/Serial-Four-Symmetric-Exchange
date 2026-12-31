import SafeSerialFour.SafeCharFour
import SafeSerialFour.MonoEndpointFinish

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Transport a locally monomial triple of an actual endpoint into the
full four-row chart. -/
theorem all_retain_mono_impossible [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (f : Fin 4↪J)
    (hAf : (A.submatrix id f).det≠0) (hBf : (B.submatrix f id).det≠0)
    (u : Fin 4) (e : Equiv.Perm (Fin 3)) (hB : (omitB3 B f u 3).det≠0)
    (hD : ∀ i : Fin 3,A (u.succAbove (e i)) (f i.castSucc)*
      B (f i.castSucc) (u.succAbove (e i))≠0)
    (hM : MonoSide3 ((omitA3 A f u 3).submatrix e id) ((omitB3 B f u 3).submatrix id e)) : False := by
  obtain ⟨p,p0,p1,p2,p3⟩ := PairData.exists_perm_four
    (u.succAbove (e 0)) (u.succAbove (e 1)) (u.succAbove (e 2)) u
    (fun he=>by have hh := e.injective (Fin.succAbove_right_injective he); omega)
    (fun he=>by have hh := e.injective (Fin.succAbove_right_injective he); omega)
    (Fin.succAbove_ne _ _)
    (fun he=>by have hh := e.injective (Fin.succAbove_right_injective he); omega)
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hp (i : Fin 3) : p i.castSucc=u.succAbove (e i) := by fin_cases i <;> assumption
  have hcast (i : Fin 3) : (3 : Fin 4).succAbove i=i.castSucc := by fin_cases i <;> rfl
  have hEqB : (B.submatrix (fun i : Fin 3=>f i.castSucc) (fun i : Fin 3=>p i.castSucc)) =
      (omitB3 B f u 3).submatrix id e := by
    ext i j
    simp [Matrix.submatrix_apply,omitB3,hp,hcast]
  let E : MonoEndpoint A B := {
    f := f
    e := p
    fullA := hAf
    fullB := hBf
    active := fun i=>by simpa [hp] using hD i
    mono := fun i j hij=>by
      have hh := hM.diagonal i j hij
      simpa [Matrix.submatrix_apply,omitA3,hcast,hp] using hh
    recip := fun i j hij=>by
      have hh := hM.reciprocal i j hij
      simpa [Matrix.submatrix_apply,omitB3,hcast,hp] using hh
    localB := by rw [hEqB]; exact (col_perm_det_ne_zero _ e).mpr hB
  }
  exact E.impossible hMin

/-- Actual full endpoint never has a legal subtriple in which all three
retained labels have local activity. This uses the verified local matching
theorem, not a trace assumption on those labels. -/
theorem minimum_all_retain_impossible [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (f : Fin 4↪J)
    (hAf : (A.submatrix id f).det≠0) (hBf : (B.submatrix f id).det≠0)
    (u : Fin 4) (hA : (omitA3 A f u 3).det≠0) (hB : (omitB3 B f u 3).det≠0)
    (hAct : ∀ d : Fin 3,∃ i : Fin 3,
      A (u.succAbove i) (f d.castSucc)*B (f d.castSucc) (u.succAbove i)≠0) : False := by
  have hcast (i : Fin 3) : (3 : Fin 4).succAbove i=i.castSucc := by fin_cases i <;> rfl
  have hAct' : ∀ d : Fin 3,∃ i,(omitA3 A f u 3) i d*(omitB3 B f u 3) d i≠0 := by
    intro d
    obtain ⟨i,hi⟩ := hAct d
    exact ⟨i,by simpa [omitA3,omitB3,Matrix.submatrix_apply,hcast] using hi⟩
  obtain ⟨e,hD,_,hM⟩ := local_perfect_matching _ _ hA hB
    (no_localReach_of_endpoint A B (minimum_noFlag A B hMin) f hAf hBf u 3 hA hB) hAct'
  have hD' (i : Fin 3) : A (u.succAbove (e i)) (f i.castSucc)*
      B (f i.castSucc) (u.succAbove (e i))≠0 :=
    by simpa [omitA3,omitB3,Matrix.submatrix_apply,hcast] using hD i
  rcases hM with hM|hM
  · exact all_retain_mono_impossible A B hMin f hAf hBf u e hB hD' hM
  · have hAf' : (B.transpose.submatrix id f).det≠0 := by
      change (B.submatrix f id).transpose.det≠0
      rw [Matrix.det_transpose]; exact hBf
    have hBf' : (A.transpose.submatrix f id).det≠0 := by
      change (A.submatrix id f).transpose.det≠0
      rw [Matrix.det_transpose]; exact hAf
    have hB' : (omitB3 A.transpose f u 3).det≠0 := by
      have he : omitB3 A.transpose f u 3=(omitA3 A f u 3).transpose := rfl
      rw [he,Matrix.det_transpose]; exact hA
    have hM' : MonoSide3 ((omitA3 B.transpose f u 3).submatrix e id)
        ((omitB3 A.transpose f u 3).submatrix id e) := hM
    exact all_retain_mono_impossible B.transpose A.transpose (minimum_transpose A B hMin)
      f hAf' hBf' u e hB' (fun i=>by simpa [Matrix.transpose_apply,mul_comm] using hD' i) hM'

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_all_retain_impossible
