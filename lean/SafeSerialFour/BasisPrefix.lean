import SafeSerialFour.SafeCharFour
import ExactExchange.BasisTransition

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable section

/-- An ordered initialSegment of a four-element injection. -/
def initialSegment {V : Type} (f : Fin 4 ↪ V) (k : ℕ) (hk : k ≤ 4) : Fin k ↪ V :=
  ⟨fun i => f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by
    intro i j h
    apply Fin.ext
    exact congrArg (fun a : Fin 4 => a.val) (f.injective h)⟩

/-- Exact rectangular serial-four predicate. The row ordering is a permutation
and the donor ordering injective. Every initialSegment, including the full four, 
has both nonsingular paired minors. -/
def Serial4 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∃ (r : Equiv.Perm (Fin 4)) (d : Fin 4 ↪ J), ∀ (k : ℕ) (hk : k ≤ 4),
    (A.submatrix (initialSegment r.toEmbedding k hk) (initialSegment d k hk)).det ≠ 0 ∧
    (B.submatrix (initialSegment d k hk) (initialSegment r.toEmbedding k hk)).det ≠ 0

/-- The exact prescribed rows of a nonsingular square transition matrix. -/
def transitionA (T : Matrix J J K) (x : Fin 4 ↪ J) : Matrix (Fin 4) J K :=
  T.submatrix x id

def transitionB (T : Matrix J J K) (x : Fin 4 ↪ J) : Matrix J (Fin 4) K :=
  T⁻¹.submatrix id x

/-- Identity product of the two rectangular transition factors. -/
theorem transition_identity (T : Matrix J J K) (hT : T.det ≠ 0)
    (x : Fin 4 ↪ J) : transitionA T x * transitionB T x = 1 := by
  have h := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  ext i j
  have he := congrArg (fun M : Matrix J J K => M (x i) (x j)) h
  have h1 : (1 : Matrix J J K) (x i) (x j) =
      (1 : Matrix (Fin 4) (Fin 4) K) i j := by
    by_cases hij : i = j
    · subst j
      simp
    · have hx : x i ≠ x j := fun hh => hij (x.injective hh)
      simp [Matrix.one_apply, hij, hx]
  change (transitionA T x * transitionB T x) i j =
    (1 : Matrix (Fin 4) (Fin 4) K) i j
  have hh : (transitionA T x * transitionB T x) i j =
      (T * T⁻¹) (x i) (x j) := by
    rfl
  exact hh.trans (he.trans h1)

/-- Literal ambient ordering of the prescribed target coordinates. -/
def ambientOrder (x : Fin 4 ↪ J) (r : Equiv.Perm (Fin 4)) : Fin 4 ↪ J :=
  r.toEmbedding.trans x

/-- Literal serial symmetric exchange of a prescribed four-set between
the standard-coordinate basis and the columns of invertible T.
Both determinant tests are of full replacement matrices in the ORIGINAL
ambient coordinate system. No intermediate step outside the prescription
is permitted; the same row/donor order is used for all prefixes. -/
def ActualSerial4 (T : Matrix J J K) (x : Fin 4 ↪ J) : Prop :=
  ∃ (r : Equiv.Perm (Fin 4)) (d : Fin 4 ↪ J), ∀ (k : ℕ) (hk : k ≤ 4),
    (MatroidGap.replaceColumns T
      (initialSegment (ambientOrder x r) k hk) (initialSegment d k hk)).det ≠ 0 ∧
    (T * MatroidGap.replaceColumns T⁻¹
      (initialSegment d k hk) (initialSegment (ambientOrder x r) k hk)).det ≠ 0

/-- Exact equivalence of the whole-basis serial predicate and paired
rectangular initialSegment minors. This proves the reduction, not existence
of serial-four chains. -/
theorem actualSerial4_iff (T : Matrix J J K) (hT : T.det ≠ 0)
    (x : Fin 4 ↪ J) : ActualSerial4 T x ↔ Serial4 (transitionA T x) (transitionB T x) := by
  classical
  unfold ActualSerial4 Serial4
  constructor
  · rintro ⟨r,d,h⟩
    refine ⟨r,d,fun k hk => ?_⟩
    obtain ⟨ha,hb⟩ := h k hk
    rw [MatroidGap.replaceColumns_det] at ha
    rw [Matrix.det_mul,MatroidGap.replaceColumns_det] at hb
    refine ⟨?_,?_⟩
    · change (T.submatrix (initialSegment (ambientOrder x r) k hk) (initialSegment d k hk)).det ≠ 0
      exact ha
    · change (T⁻¹.submatrix (initialSegment d k hk) (initialSegment (ambientOrder x r) k hk)).det ≠ 0
      intro hz
      apply hb
      rw [hz,mul_zero]
  · rintro ⟨r,d,h⟩
    refine ⟨r,d,fun k hk => ?_⟩
    obtain ⟨ha,hb⟩ := h k hk
    refine ⟨?_,?_⟩
    · rw [MatroidGap.replaceColumns_det]
      exact ha
    · rw [Matrix.det_mul,MatroidGap.replaceColumns_det]
      exact mul_ne_zero hT hb

/-- The precise mathematical goal of the ordinary manuscript, expressed
without assuming the theorem. No existence proof is asserted here. -/
def RectangularConjecture : Prop :=
  ∀ (J K : Type) [Fintype J] [DecidableEq J] [Field K] [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K),
    A * B = 1 → Serial4 A B

/-- Conditional transfer of a rectangular theorem to literal full-matrix
symmetric exchange. The hypothesis is explicit and is NOT discharged by
this module. -/
theorem rectangular_to_actual (h : RectangularConjecture)
    [SafeCharFour K] (T : Matrix J J K) (hT : T.det ≠ 0) (x : Fin 4 ↪ J) :
    ActualSerial4 T x :=
  (actualSerial4_iff T hT x).2 (h J K (transitionA T x) (transitionB T x)
    (transition_identity T hT x))

#print axioms transition_identity
#print axioms actualSerial4_iff
#print axioms rectangular_to_actual

end
end SafeSerialFour
