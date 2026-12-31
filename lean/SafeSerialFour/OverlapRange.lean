import SafeSerialFour.ActualNearTight

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K R J X : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype X]

/-- In an actual rank-two column space, any two columns with a nonzero
two-row determinant span the entire range. -/
theorem rank_two_range_span (M : Matrix R X K) (hRank : M.rank = 2)
    (r s : R) (g h : X)
    (hMinor : (M.submatrix (![r,s] : Fin 2 → R) ![g,h]).det ≠ 0)
    {v : R → K} (hv : v ∈ LinearMap.range M.mulVecLin) :
    ∃ a b : K, ∀ i, v i = a*M i g + b*M i h := by
  classical
  let C : Matrix R (Fin 2) K := M.submatrix id ![g,h]
  have hminor : (C.submatrix (![r,s] : Fin 2 → R) id).det ≠ 0 := hMinor
  have hLow := Matrix.rank_submatrix_le C (![r,s] : Fin 2 → R) id
  rw [Matrix.rank_of_det_ne_zero hminor,Fintype.card_fin] at hLow
  have hHigh := Matrix.rank_le_card_width C
  rw [Fintype.card_fin] at hHigh
  have hC : C.rank = 2 := Nat.le_antisymm hHigh hLow
  have hle : LinearMap.range C.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨j,rfl⟩ := hx
    exact ⟨![g,h] j,rfl⟩
  have hEq := Submodule.eq_of_le_of_finrank_le hle (show M.rank ≤ C.rank by omega)
  have hvC : v ∈ LinearMap.range C.mulVecLin := hEq.symm ▸ hv
  obtain ⟨w,hw⟩ := hvC
  refine ⟨w 0,w 1,fun i => ?_⟩
  have hh := congrFun hw i
  change (∑ j : Fin 2, C i j * w j) = v i at hh
  rw [Fin.sum_univ_two] at hh
  rw [← hh]
  change M i g*w 0 + M i h*w 1 = _
  ring

/-- A rank-three matrix on four columns has a genuinely nonzero null
vector. -/
theorem rank_three_kernel (M : Matrix X (Fin 4) K) (hRank : M.rank = 3) :
    ∃ w : Fin 4 → K, w ≠ 0 ∧ M.mulVec w = 0 := by
  have hh := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = 4 at hh
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨w.val,fun h => hw (Subtype.ext h),w.property⟩

/-- If two original donor subsets cover the ground, the kernel of the
second row block lies in the image of the first column block, even
when the two subsets overlap. -/
theorem cover_kernel_range (A : Matrix R J K) (B : Matrix J R K)
    (hAB : A*B=1) (S T : Finset J) (hcover : S∪T=Finset.univ)
    (w : R → K) (hker : (rowBlock B T).mulVec w = 0) :
    w ∈ LinearMap.range (columnBlock A S).mulVecLin := by
  classical
  let z : ↥S → K := fun d => B.mulVec w d.val
  refine ⟨z,?_⟩
  funext i
  change (∑ d : ↥S, A i d.val * B.mulVec w d.val) = w i
  rw [Finset.sum_coe_sort S (fun d => A i d * B.mulVec w d)]
  calc
    _ = ∑ d : J, A i d * B.mulVec w d := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro d _ hd
      have ht : d ∈ T := by
        have hh : d ∈ S∪T := by rw [hcover]; simp
        exact (Finset.mem_union.mp hh).resolve_left hd
      have hz := congrFun hker ⟨d,ht⟩
      change B.mulVec w d = 0 at hz
      rw [hz,mul_zero]
    _ = (A.mulVec (B.mulVec w)) i := rfl
    _ = w i := by rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]

/-- Identity reconstruction restricted to one side of a covering rank
cut, when all atoms on the other side annihilate the specified column. -/
theorem column_reconstruct_cover (A : Matrix R J K) (B : Matrix J R K)
    (hAB : A*B=1) (S T : Finset J) (hcover : S∪T = Finset.univ)
    (g : J) (hZero : ∀ d ∈ T, (B*A) d g = 0) (i : R) :
    ∑ d ∈ S, A i d * (B*A) d g = A i g := by
  have he : A*(B*A)=A := by rw [← Matrix.mul_assoc,hAB,Matrix.one_mul]
  have hh := congrArg (fun M : Matrix R J K => M i g) he
  calc
    _ = ∑ d : J, A i d * (B*A) d g := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro d _ hd
      have ht : d ∈ T := by
        have hh : d ∈ S∪T := by rw [hcover]; simp
        exact (Finset.mem_union.mp hh).resolve_left hd
      rw [hZero d ht,mul_zero]
    _ = _ := hh

theorem row_reconstruct_cover (A : Matrix R J K) (B : Matrix J R K)
    (hAB : A*B=1) (S T : Finset J) (hcover : S∪T = Finset.univ)
    (g : J) (hZero : ∀ d ∈ S, (B*A) g d = 0) (i : R) :
    ∑ d ∈ T, (B*A) g d * B d i = B g i := by
  have he : (B*A)*B=B := by rw [Matrix.mul_assoc,hAB,Matrix.mul_one]
  have hh := congrArg (fun M : Matrix J R K => M g i) he
  calc
    _ = ∑ d : J, (B*A) g d * B d i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro d _ hd
      have hs : d ∈ S := by
        have hh : d ∈ S∪T := by rw [hcover]; simp
        exact (Finset.mem_union.mp hh).resolve_right hd
      rw [hZero d hs,zero_mul]
    _ = _ := hh

#print axioms rank_two_range_span
#print axioms rank_three_kernel
#print axioms cover_kernel_range
#print axioms column_reconstruct_cover
#print axioms row_reconstruct_cover

end SafeSerialFour
