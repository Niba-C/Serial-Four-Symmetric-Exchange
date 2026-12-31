import ExactExchange.CommonMinor
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators Matrix

namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Every traced donor in a rectangular identity frame is in some actual
full common endpoint. Uses a determinant difference, not a potentially
vanishing trace multiplier, so valid in every characteristic. -/
theorem gram_trace_nonzero_full_endpoint
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (g : J) (ht : (B*A) g g≠0) :
    ∃ f : Fin 4 ↪ J, g ∈ Set.range f ∧
      (A.submatrix id f).det≠0 ∧ (B.submatrix f id).det≠0 := by
  classical
  letI : LinearOrder J := LinearOrder.lift'
    (Fintype.equivFin J) (Fintype.equivFin J).injective
  by_contra hNo
  let w : J → K := fun h => if h=g then 0 else 1
  let B₀ : Matrix J (Fin 4) K := fun h i => w h * B h i
  let U : Matrix (Fin 4) Unit K := fun i _ => A i g
  let V : Matrix Unit (Fin 4) K := fun _ i => B g i
  have hProduct : A*B₀ = 1-U*V := by
    rw [← hAB]
    ext i j
    change (∑ h : J,A i h*(w h*B h j)) =
      (∑ h : J,A i h*B h j)-(∑ _ : Unit,A i g*B g j)
    simp only [Fintype.sum_unique]
    have he : (∑ h : J,A i h*(w h*B h j)) =
        ∑ h ∈ Finset.univ.erase g,A i h*B h j := by
      calc
        _ = (∑ h ∈ Finset.univ.erase g,A i h*(w h*B h j))+
            A i g*(w g*B g j) := (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ g)).symm
        _ = _ := by
          simp only [w,if_pos rfl,zero_mul,mul_zero,add_zero]
          apply Finset.sum_congr rfl
          intro h hh
          simp [w,(Finset.mem_erase.mp hh).1]
    rw [he]
    have hh : (∑ h ∈ Finset.univ.erase g,A i h*B h j)+A i g*B g j =
        ∑ h : J,A i h*B h j := Finset.sum_erase_add Finset.univ _ (Finset.mem_univ g)
    linear_combination hh
  have hDet : (A*B₀).det = 1-(B*A) g g := by
    rw [hProduct,Matrix.det_one_sub_mul_comm,Matrix.det_unique]
    change 1-(∑ i : Fin 4,B g i*A i g)=1-(∑ i : Fin 4,B g i*A i g)
    rfl
  have hSame : (A*B₀).det=(A*B).det := by
    rw [Matrix.det_mul_eq_sum_powersetCard,Matrix.det_mul_eq_sum_powersetCard]
    apply Finset.sum_congr rfl
    intro T _
    let f : Fin 4 ↪ J := (Set.powersetCard.ofFinEmbEquiv.symm T).toEmbedding
    change (A.submatrix id f).det*(B₀.submatrix f id).det =
      (A.submatrix id f).det*(B.submatrix f id).det
    have hScale : B₀.submatrix f id =
        Matrix.diagonal (fun i => w (f i))*(B.submatrix f id) := by
      ext i j
      rw [Matrix.diagonal_mul]
      rfl
    have hIn (i : Fin 4) : f i ∈ T :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (f i)).mp ⟨i,rfl⟩
    rw [hScale,Matrix.det_mul,Matrix.det_diagonal]
    by_cases hg : g∈T
    · have hg' : g ∈ Set.range f :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T g).mpr hg
      obtain ⟨i,hi⟩ := hg'
      have hz : (∏ i : Fin 4,w (f i))=0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w,hi])
      have hz' : (A.submatrix id f).det*(B.submatrix f id).det=0 := by
        by_contra hn
        exact hNo ⟨f,⟨i,hi⟩,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩
      rw [hz,zero_mul,mul_zero,hz']
    · have hz : (∏ i : Fin 4,w (f i))=1 := by
        apply Finset.prod_eq_one
        intro i _
        have he : f i≠g := fun h=>hg (h ▸ hIn i)
        simp [w,he]
      rw [hz,one_mul]
  rw [hDet,hAB,Matrix.det_one] at hSame
  exact ht (by linear_combination -hSame)

end
end SerialFour

#print axioms SerialFour.gram_trace_nonzero_full_endpoint
