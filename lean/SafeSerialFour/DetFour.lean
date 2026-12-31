import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Shape

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem det_four (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0*(M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
        M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1)-
      M 0 1*(M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
        M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0)+
      M 0 2*(M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
        M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0)-
      M 0 3*(M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
        M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-(1:K)) ^ 0 * M 0 0 * _ + (-1:K)^1*M 0 1*_+
    (-1:K)^2*M 0 2*_+(-1:K)^3*M 0 3*_ = _
  have h12 : (1:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h21 : (2:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h22 : (2:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h31 : (3:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h32 : (3:Fin 4).succAbove (2:Fin 3)=2 := by decide
  norm_num [h12,h21,h22,h31,h32]
  <;> ring

theorem pairedFull_iff_ordered [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) {r s k l : Fin 4}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (g h p q : J) :
    PairedFull A B g h p q ↔
      (A.submatrix ![r,s,k,l] ![g,h,p,q]).det≠0∧
      (B.submatrix ![g,h,p,q] ![r,s,k,l]).det≠0 := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
  have heA : (A.submatrix id ![g,h,p,q]).submatrix e id = A.submatrix ![r,s,k,l] ![g,h,p,q] := by
    ext i j
    fin_cases i <;> simp [Matrix.submatrix_apply,he0,he1,he2,he3]
  have heB : (B.submatrix ![g,h,p,q] id).submatrix id e = B.submatrix ![g,h,p,q] ![r,s,k,l] := by
    ext i j
    change B (![g,h,p,q] i) (e j) = B (![g,h,p,q] i) (![r,s,k,l] j)
    fin_cases j <;> simp [he0,he1,he2,he3]
  unfold PairedFull
  rw [←heA,←heB,row_perm_det_ne_zero,col_perm_det_ne_zero]

theorem pairedFull_permute_labels [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hFull : PairedFull A B g h p q) (e : Equiv.Perm (Fin 4)) :
    PairedFull A B (![g,h,p,q] (e 0)) (![g,h,p,q] (e 1))
      (![g,h,p,q] (e 2)) (![g,h,p,q] (e 3)) := by
  let f : Fin 4→J := ![g,h,p,q]
  have heA : (A.submatrix id f).submatrix id e =
      A.submatrix id ![f (e 0),f (e 1),f (e 2),f (e 3)] := by
    ext i j
    fin_cases j <;> rfl
  have heB : (B.submatrix f id).submatrix e id =
      B.submatrix ![f (e 0),f (e 1),f (e 2),f (e 3)] id := by
    ext i j
    fin_cases i <;> rfl
  exact ⟨heA ▸ (col_perm_det_ne_zero _ e).mpr hFull.1,
    heB ▸ (row_perm_det_ne_zero _ e).mpr hFull.2⟩

/-- The two common permutations of the last labels needed in the dense O shape. -/
theorem pairedFull_first_last_middle [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hf : PairedFull A B g h p q) : PairedFull A B g q h p := by
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four 0 3 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [e0,e1,e2,e3] using pairedFull_permute_labels hf e

theorem pairedFull_last_third_first [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hf : PairedFull A B g h p q) : PairedFull A B q p g h := by
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four 3 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [e0,e1,e2,e3] using pairedFull_permute_labels hf e

theorem pairedFull_first_last_third [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hf : PairedFull A B g h p q) : PairedFull A B g q p h := by
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four 0 3 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [e0,e1,e2,e3] using pairedFull_permute_labels hf e

end
end SafeSerialFour

#print axioms SafeSerialFour.det_four
#print axioms SafeSerialFour.pairedFull_iff_ordered
