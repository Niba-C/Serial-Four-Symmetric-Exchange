import SafeSerialFour.FinalMain
import SerialFour.CharThreeFinalMain
import SerialFour.BinaryAmbient
import Mathlib.Algebra.CharP.Basic

/-! Sharp characteristic classification of the literal prescribed-four
matrix theorem. The renamed safe-characteristic library is a verified
token-only copy of the frozen proof, sharing the exact same ExactExchange
source and pinned Mathlib. The characteristic-three branch is separately
proved. Sharpness uses the known binary counterexample (Mira), with its
explicit verified ambient completion. -/

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The two independently compiled libraries use the very same concrete
prefix ordering. This is a definitional statement about an injection,
not an equivalence asserted for opaque serial predicates. -/
private theorem safe_prefix_eq {W : Type} (f : Fin 4↪W) (k : ℕ) (hk : k≤4) :
    SafeSerialFour.initialSegment f k hk=initialSegment f k hk := by
  ext i
  rfl

/-- Positive half: exact literal paired-prefix determinants for every
field of characteristic other than two. -/
theorem serial_four_ne_two
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (h2 : (2:K)≠0) : Serial4 A B := by
  by_cases h3 : (3:K)=0
  · letI : CharP K 3 :=
      (CharP.charP_iff_prime_eq_zero (R:=K) (by decide : Nat.Prime 3)).mpr
        (by simpa using h3)
    exact serial_four_charThree A B hAB
  · obtain ⟨r,d,h⟩ := SafeSerialFour.serial_four_ne_two_three A B hAB h2 h3
    refine ⟨r,d,fun k hk=>?_⟩
    have hh := h k hk
    rw [safe_prefix_eq r.toEmbedding k hk,safe_prefix_eq d k hk] at hh
    exact hh

/-- The actual full ambient claim for an arbitrary nonsingular transition
matrix and a prescribed injection of four positions, not just rank four. -/
theorem actual_serial_four_ne_two
    (T : Matrix J J K) (hT : T.det≠0) (x : Fin 4↪J) (h2 : (2:K)≠0) :
    ActualSerial4 T x :=
  (actualSerial4_iff T hT x).mpr
    (serial_four_ne_two (transitionA T x) (transitionB T x) (transition_identity T hT x) h2)

/-- Universality over every finite donor set, at one fixed field. -/
def UniversalRectangularFour (K : Type) [Field K] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K), A*B=1→Serial4 A B

/-- Universality over every finite ambient rank and every four prescribed
positions, at one fixed field. -/
def UniversalAmbientFour (K : Type) [Field K] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J]
    (T : Matrix J J K),T.det≠0→∀ x : Fin 4↪J,ActualSerial4 T x

/-- Sharp field classification, with the converse witnessed by the prior
binary example in every characteristic-two field. -/
theorem universal_rectangular_four_iff (K : Type) [Field K] :
    UniversalRectangularFour K ↔ (2:K)≠0 := by
  constructor
  · intro h h2
    letI : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (R:=K) (by decide : Nat.Prime 2)).mpr
        (by simpa using h2)
    obtain ⟨A,B,hAB,hNo⟩ := BinarySharpness.char2_counterexample K
    have hh := h (Fin 8) A B hAB
    exact hNo hh
  · intro h2 J _ _ A B hAB
    exact serial_four_ne_two A B hAB h2

/-- The same exact iff for genuine ambient exchange, with an explicit
nonsingular rank-eight binary witness whenever the field has
characteristic two. -/
theorem universal_ambient_four_iff (K : Type) [Field K] :
    UniversalAmbientFour K ↔ (2:K)≠0 := by
  constructor
  · intro h h2
    letI : CharP K 2 :=
      (CharP.charP_iff_prime_eq_zero (R:=K) (by decide : Nat.Prime 2)).mpr
        (by simpa using h2)
    obtain ⟨T,x,hT,hNo⟩ := BinarySharpness.char2_ambient_counterexample K
    exact hNo (h (Fin 8) T hT x)
  · intro h2 J _ _ T hT x
    exact actual_serial_four_ne_two T hT x h2

/-- Characteristic as the actual natural-number ringChar, rather than
only its equivalent scalar condition. -/
private theorem ringChar_two_iff (K : Type) [Field K] :
    ringChar K=2 ↔ (2:K)=0 := by
  have h : ringChar K=2 ↔ CharP K 2 := ringChar.eq_iff
  exact h.trans (by simpa using
    (CharP.charP_iff_prime_eq_zero (R:=K) (by decide : Nat.Prime 2)))

theorem universal_rectangular_four_iff_characteristic (K : Type) [Field K] :
    UniversalRectangularFour K ↔ ringChar K≠2 :=
  (universal_rectangular_four_iff K).trans (not_congr (ringChar_two_iff K)).symm

theorem universal_ambient_four_iff_characteristic (K : Type) [Field K] :
    UniversalAmbientFour K ↔ ringChar K≠2 :=
  (universal_ambient_four_iff K).trans (not_congr (ringChar_two_iff K)).symm

namespace SharpLiteral

/-- The same positive result with no serial predicate or ordering
abbreviation in its statement. -/
theorem literal_rectangular_four_ne_two
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (h2 : (2:K)≠0) :
    ∃ (r : Equiv.Perm (Fin 4)) (d : Fin 4↪J),∀ (k : ℕ) (hk : k≤4),
      (A.submatrix
        (fun i : Fin k=>r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)).det≠0∧
      (B.submatrix
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
        (fun i : Fin k=>r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)).det≠0 := by
  obtain ⟨r,d,h⟩ := serial_four_ne_two A B hAB h2
  exact ⟨r,d,fun k hk=>h k hk⟩

/-- Pointwise literal replacement of chosen identity columns by columns
of the original transition matrix. -/
def literalReplacement {W : Type} (T : Matrix J J K) (t d : W→J) :
    Matrix J J K := by
  classical
  exact Matrix.of fun i j=>if h : ∃ w,t w=j then T i (d (Classical.choose h))
    else if i=j then 1 else 0

theorem literalReplacement_eq {W : Type} [Fintype W]
    (T : Matrix J J K) (t d : W↪J) :
    literalReplacement T t d=MatroidGap.replaceColumns T t d := by
  classical
  ext i j
  unfold literalReplacement MatroidGap.replaceColumns
  simp only [Matrix.of_apply] <;> split_ifs <;> rfl

/-- Actual original-ambient replacement matrices expanded pointwise.
The same two orderings work at every prefix and no extra label is moved. -/
theorem literal_ambient_four_ne_two
    (T : Matrix J J K) (hT : T.det≠0) (x : Fin 4↪J) (h2 : (2:K)≠0) :
    ∃ (r : Equiv.Perm (Fin 4)) (d : Fin 4↪J),∀ (k : ℕ) (hk : k≤4),
      (literalReplacement T
        (fun i : Fin k=>x (r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩))
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)).det≠0∧
      (T*literalReplacement T⁻¹
        (fun i : Fin k=>d ⟨i.val,lt_of_lt_of_le i.isLt hk⟩)
        (fun i : Fin k=>x (r ⟨i.val,lt_of_lt_of_le i.isLt hk⟩))).det≠0 := by
  obtain ⟨r,d,h⟩ := actual_serial_four_ne_two T hT x h2
  refine ⟨r,d,fun k hk=>?_⟩
  let t := initialSegment (ambientOrder x r) k hk
  let u := initialSegment d k hk
  change (literalReplacement T t u).det≠0∧
    (T*literalReplacement T⁻¹ u t).det≠0
  rw [literalReplacement_eq T t u,literalReplacement_eq T⁻¹ u t]
  exact h k hk

end SharpLiteral
end
end SerialFour

#print axioms SerialFour.serial_four_ne_two
#print axioms SerialFour.actual_serial_four_ne_two
#print axioms SerialFour.universal_rectangular_four_iff
#print axioms SerialFour.universal_ambient_four_iff
#print axioms SerialFour.SharpLiteral.literal_rectangular_four_ne_two
#print axioms SerialFour.SharpLiteral.literal_ambient_four_ne_two

#print axioms SerialFour.universal_rectangular_four_iff_characteristic
#print axioms SerialFour.universal_ambient_four_iff_characteristic
