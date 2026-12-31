import SafeSerialFour.SafeCharFour
import SafeSerialFour.LocalMono

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

theorem reciprocal_entry_nonzero (M : Matrix (Fin 3) (Fin 3) K)
    (hDiag : ∀ i,M i i≠0) (hRec : ∀ i j,i≠j→M i j*M j i=M i i*M j j)
    (i j : Fin 3) : M i j≠0 := by
  by_cases he : i=j
  · simpa [he] using hDiag j
  · have h : M i j*M j i≠0 := by rw [hRec i j he]; exact mul_ne_zero (hDiag i) (hDiag j)
    exact (mul_ne_zero_iff.mp h).1

theorem reciprocal_nonprincipal [SafeCharFour K] (M : Matrix (Fin 3) (Fin 3) K)
    (hDet : M.det≠0) (hDiag : ∀ i,M i i≠0)
    (hRec : ∀ i j,i≠j→M i j*M j i=M i i*M j j)
    {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    M i i*M k j-M i j*M k i≠0 := by
  intro hz
  have h1 := hRec i j hij
  have h2 := hRec i k hik
  have h3 := hRec j k hjk
  have h4 : M j j*M k i-M j i*M k j=0 := by
    have he : M i i*(M j j*M k i-M j i*M k j)=0 := by
      linear_combination -M k i*h1-M j i*hz
    exact (mul_eq_zero.mp he).resolve_left (hDiag i)
  have h5 : M i i*M j k-M i k*M j i=0 := by
    have he : (M i i*M j k-M i k*M j i)*M k j=0 := by
      linear_combination M i i*h3-M j j*h2+M i k*h4
    exact (mul_eq_zero.mp he).resolve_right (reciprocal_entry_nonzero M hDiag hRec k j)
  have hprop : ∀ t,M j t=(M j i/M i i)*M i t := by
    intro t
    have hall : t=i∨t=j∨t=k := by
      fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hall with ht|ht|ht
    · rw [ht,div_mul_cancel₀ _ (hDiag i)]
    · rw [ht]; field_simp [hDiag i]; linear_combination -h1
    · rw [ht]; field_simp [hDiag i]; linear_combination h5
  have he := det_zero_of_proportional M.transpose (Ne.symm hij) (M j i/M i i) hprop
  exact hDet (by simpa using he)

end
end SafeSerialFour

#print axioms SafeSerialFour.reciprocal_nonprincipal
