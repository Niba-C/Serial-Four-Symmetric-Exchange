import SafeSerialFour.ProjectionPair
import ExactExchange.BasisTransition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K L R : Type} [Field K] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R]

noncomputable section

/-- A literal principal border: keep the square block C and add one
coordinate r from the complementary block. -/
def border (C : Matrix L L K) (E : Matrix L R K) (F : Matrix R L K)
    (G : Matrix R R K) (r : R) : Matrix (L ⊕ Fin 1) (L ⊕ Fin 1) K :=
  Matrix.fromBlocks C
    (E.submatrix id (fun _ : Fin 1 => r))
    (F.submatrix (fun _ : Fin 1 => r) id)
    (G.submatrix (fun _ : Fin 1 => r) (fun _ : Fin 1 => r))

/-- The bordered determinant is the original determinant times the
corresponding diagonal of the Schur complement. -/
theorem border_det (C : Matrix L L K) [Invertible C] (E : Matrix L R K)
    (F : Matrix R L K) (G : Matrix R R K) (r : R) :
    (border C E F G r).det = C.det * (G - F * ⅟ C * E) r r := by
  rw [border, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]
  rfl

/-- Trace of a block matrix, expressed by its two diagonal blocks. -/
theorem trace_fromBlocks' (C : Matrix L L K) (E : Matrix L R K)
    (F : Matrix R L K) (G : Matrix R R K) :
    (Matrix.fromBlocks C E F G).trace = C.trace + G.trace := by
  change (∑ x : L ⊕ R, Matrix.fromBlocks C E F G x x) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- The upper-left block identity obtained from idempotence. -/
theorem block_corner_idempotent (C : Matrix L L K) (E : Matrix L R K)
    (F : Matrix R L K) (G : Matrix R R K)
    (hP : Matrix.fromBlocks C E F G * Matrix.fromBlocks C E F G =
      Matrix.fromBlocks C E F G) :
    C * C + E * F = C := by
  rw [Matrix.fromBlocks_multiply] at hP
  ext i j
  exact congrArg (fun M : Matrix (L ⊕ R) (L ⊕ R) K =>
    M (Sum.inl i) (Sum.inl j)) hP

/-- Trace of the Schur complement needs only the upper-left part of
idempotence, not a separate Schur idempotence/rank theorem. -/
theorem schur_trace (C : Matrix L L K) [Invertible C] (E : Matrix L R K)
    (F : Matrix R L K) (G : Matrix R R K)
    (hCE : C * C + E * F = C) :
    (G - F * ⅟ C * E).trace = C.trace + G.trace - (Fintype.card L : K) := by
  have hef : E * F = C - C * C := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hCE
  have ht : (F * ⅟ C * E).trace = (Fintype.card L : K) - C.trace := by
    calc
      (F * ⅟ C * E).trace = (F * (⅟ C * E)).trace := by rw [Matrix.mul_assoc]
      _ = ((⅟ C * E) * F).trace := Matrix.trace_mul_comm _ _
      _ = (⅟ C * (E * F)).trace := by rw [Matrix.mul_assoc]
      _ = (⅟ C * (C - C * C)).trace := by rw [hef]
      _ = (Fintype.card L : K) - C.trace := by
        rw [Matrix.mul_sub, invOf_mul_self, ← Matrix.mul_assoc,
          invOf_mul_self, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_one]
  rw [Matrix.trace_sub, ht]
  ring

/-- General bordered-principal-minor extension sum for a nonsingular
diagonal block of an idempotent matrix. -/
theorem border_sum (C : Matrix L L K) [Invertible C] (E : Matrix L R K)
    (F : Matrix R L K) (G : Matrix R R K)
    (hP : Matrix.fromBlocks C E F G * Matrix.fromBlocks C E F G =
      Matrix.fromBlocks C E F G) :
    ∑ r : R, (border C E F G r).det =
      C.det * ((Matrix.fromBlocks C E F G).trace - (Fintype.card L : K)) := by
  simp only [border_det, ← Finset.mul_sum]
  congr 1
  change (G - F * ⅟ C * E).trace =
      (Matrix.fromBlocks C E F G).trace - (Fintype.card L : K)
  rw [schur_trace C E F G (block_corner_idempotent C E F G hP),
    trace_fromBlocks']

#print axioms border_det
#print axioms trace_fromBlocks'
#print axioms block_corner_idempotent
#print axioms schur_trace
#print axioms border_sum

end
end SafeSerialFour
