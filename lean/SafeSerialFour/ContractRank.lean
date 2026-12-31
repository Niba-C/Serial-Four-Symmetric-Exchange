import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K R J : Type} [Field K] [Fintype R] [Fintype J]
  [DecidableEq R] [DecidableEq J]

noncomputable section

/-- The exact normalized chart of a fixed independent column: the
first donor is the unit vector, and the remaining block is the quotient
obtained by deleting its coordinate. -/
def upperUnit (C : Matrix Unit J K) (D : Matrix R J K) :
    Matrix (Unit ⊕ R) (Unit ⊕ J) K :=
  Matrix.fromBlocks 1 C 0 D

/-- The tail of the image of an upper-unit chart belongs to the actual
range of the quotient matrix. -/
theorem upperUnit_tail_mem (C : Matrix Unit J K) (D : Matrix R J K)
    (x : (Unit ⊕ R) → K) (hx : x ∈ LinearMap.range (upperUnit C D).mulVecLin) :
    (fun i : R => x (Sum.inr i)) ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨fun j => z (Sum.inr j),?_⟩
  funext i
  change (D *ᵥ (fun j => z (Sum.inr j))) i =
    ((Matrix.fromBlocks 1 C 0 D) *ᵥ z) (Sum.inr i)
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

/-- Any first coordinate can be adjoined to any vector in the quotient
image, with an explicit preimage in the original normalized chart. -/
theorem upperUnit_head_mem (C : Matrix Unit J K) (D : Matrix R J K)
    (a : K) (y : R → K) (hy : y ∈ LinearMap.range D.mulVecLin) :
    (Sum.elim (fun _ : Unit => a) y) ∈ LinearMap.range (upperUnit C D).mulVecLin := by
  obtain ⟨z,rfl⟩ := hy
  refine ⟨Sum.elim (fun _ : Unit => a - (C *ᵥ z) ()) z,?_⟩
  funext x
  change ((Matrix.fromBlocks 1 C 0 D) *ᵥ
    (Sum.elim (fun _ : Unit => a - (C *ᵥ z) ()) z)) x = _
  rw [Matrix.fromBlocks_mulVec]
  rcases x with u | i
  · cases u
    simp [Function.comp_def]
  · simp [Function.comp_def]

/-- Explicit linear equivalence of the range with one free coordinate and
the range of the contracted matrix. No generic rank formula is assumed. -/
def upperUnitRangeEquiv (C : Matrix Unit J K) (D : Matrix R J K) :
    (K × ↥(LinearMap.range D.mulVecLin)) ≃ₗ[K]
      ↥(LinearMap.range (upperUnit C D).mulVecLin) where
  toFun x := ⟨Sum.elim (fun _ : Unit => x.1) x.2.val,
    upperUnit_head_mem C D x.1 x.2.val x.2.property⟩
  invFun y := (y.val (Sum.inl ()),⟨fun i => y.val (Sum.inr i),
    upperUnit_tail_mem C D y.val y.property⟩)
  left_inv x := by
    rcases x with ⟨a,v⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    rcases i with u | r
    · cases u
      rfl
    · rfl
  map_add' x y := by
    apply Subtype.ext
    funext i
    rcases i with u | r
    · rfl
    · rfl
  map_smul' a x := by
    apply Subtype.ext
    funext i
    rcases i with u | r
    · rfl
    · rfl

/-- Contracting a normalized reference column drops its rank by one. -/
theorem rank_upperUnit (C : Matrix Unit J K) (D : Matrix R J K) :
    (upperUnit C D).rank = D.rank + 1 := by
  have he := (upperUnitRangeEquiv C D).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at he
  change 1 + D.rank = (upperUnit C D).rank at he
  omega

/-- The transposed normalized chart gives the identical assertion for a
fixed independent row. -/
theorem rank_lowerUnit (C : Matrix J Unit K) (D : Matrix J R K) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit K) 0 C D).rank = D.rank + 1 := by
  rw [← Matrix.rank_transpose]
  have he : (Matrix.fromBlocks (1 : Matrix Unit Unit K) 0 C D).transpose =
      upperUnit C.transpose D.transpose := by
    ext i j
    cases i <;> cases j <;> simp [upperUnit,Matrix.one_apply]
  rw [he,rank_upperUnit,Matrix.rank_transpose]

#print axioms upperUnit_tail_mem
#print axioms upperUnit_head_mem
#print axioms rank_upperUnit
#print axioms rank_lowerUnit

end
end SafeSerialFour
