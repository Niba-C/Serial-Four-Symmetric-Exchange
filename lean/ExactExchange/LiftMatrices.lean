import ExactExchange.LiftLabels
import Mathlib.LinearAlgebra.Matrix.Block

open scoped BigOperators Matrix

namespace MatroidGap
namespace WitnessChart

variable {I F G K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]
  {A : Matrix I (F ⊕ G) K} {B : Matrix (F ⊕ G) I K}

noncomputable section

/-- Original (un-normalized) rectangular minors with literal coordinate axes. -/
def actualA (c : WitnessChart A B) : Matrix c.W c.Aug K :=
  Matrix.of fun i d => match d with
    | Sum.inl d => A (c.target i) d
    | Sum.inr j => if i = j then 1 else 0

def actualB (c : WitnessChart A B) : Matrix c.Aug c.W K :=
  Matrix.of fun d j => match d with
    | Sum.inl d => B d (c.target j)
    | Sum.inr i => if i = j then 1 else 0

def rawA (c : WitnessChart A B) : Matrix c.W c.Aug K :=
  c.a0⁻¹ * c.actualA

def rawB (c : WitnessChart A B) : Matrix c.Aug c.W K :=
  c.actualB * c.b0⁻¹

def signOf (c : WitnessChart A B) : c.Aug → K
  | Sum.inl (Sum.inl f) => if f ∈ c.Fs then 1 else -1
  | _ => 1

def signedA (c : WitnessChart A B) : Matrix c.W c.Aug K :=
  c.rawA * Matrix.diagonal c.signOf

@[simp] theorem rawA_donor (c : WitnessChart A B) (i : c.W) (d : F ⊕ G) :
    c.rawA i (Sum.inl d) = c.a i d := by
  simp [rawA,actualA,a,Matrix.mul_apply]

@[simp] theorem rawB_donor (c : WitnessChart A B) (d : F ⊕ G) (i : c.W) :
    c.rawB (Sum.inl d) i = c.b d i := by
  simp [rawB,actualB,b,Matrix.mul_apply]

@[simp] theorem rawA_axis (c : WitnessChart A B) (i j : c.W) :
    c.rawA i (Sum.inr j) = c.a0⁻¹ i j := by
  simp [rawA,actualA,Matrix.mul_apply]

@[simp] theorem rawB_axis (c : WitnessChart A B) (i j : c.W) :
    c.rawB (Sum.inr i) j = c.b0⁻¹ i j := by
  simp [rawB,actualB,Matrix.mul_apply]

@[simp] theorem signedA_apply (c : WitnessChart A B) (i : c.W) (d : c.Aug) :
    c.signedA i d = c.rawA i d * c.signOf d := by
  simp [signedA, Matrix.mul_diagonal]

theorem fixedA (c : WitnessChart A B) (i : c.W) (h : ↥c.Fs) :
    c.signedA i (Sum.inl (Sum.inl h.val)) = if i = Sum.inl h then 1 else 0 := by
  simpa [signOf, h.property] using c.a_wit i (Sum.inl h)

theorem fixedB (c : WitnessChart A B) (h : ↥c.Fs) (i : c.W) :
    c.rawB (Sum.inl (Sum.inl h.val)) i = if Sum.inl h = i then 1 else 0 := by
  simpa using c.b_wit (Sum.inl h) i

theorem projectedA (c : WitnessChart A B) (i : c.R)
    (d : (c.R ⊕ c.N) ⊕ c.E) :
    c.signedA (Sum.inr i) (c.decodeLabel d) = fullA c.Ag c.U i d := by
  rcases d with (r|g) | (j|f)
  · simpa [decodeLabel,signOf] using c.a_wit (Sum.inr i) (Sum.inr r)
  · simp [decodeLabel,signOf,Ag]
  · simp [decodeLabel,signOf,U]
  · simp [decodeLabel,signOf,U,f.property]

theorem projectedB (c : WitnessChart A B) (d : (c.R ⊕ c.N) ⊕ c.E)
    (j : c.R) :
    c.rawB (c.decodeLabel d) (Sum.inr j) = fullB c.Bg c.V d j := by
  rcases d with (r|g) | (i|f)
  · simpa [decodeLabel] using c.b_wit (Sum.inr r) (Sum.inr j)
  · simp [decodeLabel,Bg]
  · simp [decodeLabel,V]
  · simp [decodeLabel,V]

/-- A common projected basis really lifts to nonsingular full minors after
adding the fixed bad-donor witness coordinates.  The column signs and
two independent normalizations are removed, preserving nonvanishing. -/
theorem lifted_augmented_nonzero (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E))
    (hf : CommonBasis c.Ag c.Bg c.U c.V f) :
    (c.actualA.submatrix id (c.liftDonors f)).det ≠ 0 ∧
    (c.actualB.submatrix (c.liftDonors f) id).det ≠ 0 := by
  classical
  let ld := c.liftDonors f
  let MA : Matrix c.W c.W K := c.signedA.submatrix id ld
  let MB : Matrix c.W c.W K := c.rawB.submatrix ld id
  let CA : Matrix ↥c.Fs c.R K := MA.submatrix Sum.inl Sum.inr
  let CB : Matrix c.R ↥c.Fs K := MB.submatrix Sum.inr Sum.inl
  have hMA : MA = Matrix.fromBlocks (1 : Matrix ↥c.Fs ↥c.Fs K) CA
      (0 : Matrix c.R ↥c.Fs K) ((fullA c.Ag c.U).submatrix id f) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change c.signedA (Sum.inl i) (ld (Sum.inl j)) =
        (1 : Matrix ↥c.Fs ↥c.Fs K) i j
      rw [show ld (Sum.inl j) = Sum.inl (Sum.inl j.val) from rfl, c.fixedA]
      simp [Matrix.one_apply]
    · rfl
    · change c.signedA (Sum.inr i) (ld (Sum.inl j)) = 0
      rw [show ld (Sum.inl j) = Sum.inl (Sum.inl j.val) from rfl, c.fixedA]
      simp
    · change c.signedA (Sum.inr i) (ld (Sum.inr j)) = fullA c.Ag c.U i (f j)
      change c.signedA (Sum.inr i) (c.decodeLabel (f j)) = _
      exact c.projectedA i (f j)
  have hMB : MB = Matrix.fromBlocks (1 : Matrix ↥c.Fs ↥c.Fs K)
      (0 : Matrix ↥c.Fs c.R K) CB ((fullB c.Bg c.V).submatrix f id) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change c.rawB (ld (Sum.inl i)) (Sum.inl j) =
        (1 : Matrix ↥c.Fs ↥c.Fs K) i j
      simp [ld,c.fixedB,Matrix.one_apply]
    · change c.rawB (ld (Sum.inl i)) (Sum.inr j) = 0
      simp [ld,c.fixedB]
    · rfl
    · change c.rawB (ld (Sum.inr i)) (Sum.inr j) = fullB c.Bg c.V (f i) j
      simp [ld,c.projectedB]
  have hA : MA.det ≠ 0 := by
    rw [hMA,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
    exact hf.1
  have hB : MB.det ≠ 0 := by
    rw [hMB,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
    exact hf.2
  have hAeq : MA =
      (c.a0⁻¹ * c.actualA.submatrix id ld) *
        Matrix.diagonal (fun w : c.W => c.signOf (ld w)) := by
    ext i j
    change c.signedA i (ld j) = _
    rw [signedA,Matrix.mul_diagonal,Matrix.mul_diagonal]
    congr 1
  have hBeq : MB = c.actualB.submatrix ld id * c.b0⁻¹ := by
    ext i j
    simp [MB,rawB,Matrix.mul_apply]
  constructor
  · intro h
    apply hA
    rw [hAeq,Matrix.det_mul,Matrix.det_mul,h,mul_zero,zero_mul]
  · intro h
    apply hB
    rw [hBeq,Matrix.det_mul,h,zero_mul]

end
end WitnessChart

#print axioms WitnessChart.lifted_augmented_nonzero

end MatroidGap
