import ExactExchange.CommonMinor
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Matrix

namespace SafeSerialFour
noncomputable section

variable {K J : Type*} [Field K]

/-- The prefix of an indexed embedding. -/
def takeEmbedding {n : ℕ} (f : Fin n ↪ J) (k : ℕ) (hk : k ≤ n) :
    Fin k ↪ J := (Fin.castLEEmb hk).trans f

@[simp] theorem takeEmbedding_apply {n : ℕ} (f : Fin n ↪ J)
    (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    takeEmbedding f k hk i = f (Fin.castLE hk i) := rfl

/-- Genuine nested paired minors, of every prefix length. -/
def SerialFlag {n : ℕ} (A : Matrix (Fin n) J K) (B : Matrix J (Fin n) K) : Prop :=
  ∃ (r : Equiv.Perm (Fin n)) (d : Fin n ↪ J),
    ∀ (k : ℕ) (hk : k ≤ n),
      (A.submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk)).det ≠ 0 ∧
      (B.submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk)).det ≠ 0

def IsActive {n : ℕ} (A : Matrix (Fin n) J K) (B : Matrix J (Fin n) K) (d : J) : Prop :=
  ∃ i, A i d ≠ 0 ∧ B d i ≠ 0

def IsBilateral {n : ℕ} (A : Matrix (Fin n) J K) (B : Matrix J (Fin n) K) (d : J) : Prop :=
  (∃ i, A i d ≠ 0) ∧ (∃ i, B d i ≠ 0)

end
end SafeSerialFour

#print axioms SafeSerialFour.takeEmbedding_apply
