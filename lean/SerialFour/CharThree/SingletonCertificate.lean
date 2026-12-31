import SerialFour.SingletonRep

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K : Type} [Field K]

/-- Exact normalized prefix certificate without characteristic assumptions.
The row permutation and donor identity embedding encode the literal
order; every prefix is checked, including size four. -/
theorem certificate_of_tests_c3 (v : Fin 4→AtomRep K) {r s t u : Fin 4}
    (rs : r≠s) (rt : r≠t) (ru : r≠u) (st : s≠t) (su : s≠u) (tu : t≠u)
    (a1 : oneA v r≠0) (b1 : oneB v r≠0)
    (a2 : twoA v r s≠0) (b2 : twoB v r s≠0)
    (a3 : threeA v r s t≠0) (b3 : threeB v r s t≠0)
    (a4 : fourA v r s t u≠0) (b4 : fourB v r s t u≠0) :
    SerialFlag (normA v) (normB v) := by
  obtain ⟨p,p0,p1,p2,p3⟩ := PairData.exists_perm_four r s t u rs rt ru st su tu
  let d : Fin 4 ↪ Fin 4 := Function.Embedding.refl _
  refine ⟨p,d,?_⟩
  intro k hk
  have hcases : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · simp [Matrix.det_fin_zero]
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    change normA v (p 0) 0≠0 ∧ normB v 0 (p 0)≠0
    rw [p0]
    exact ⟨a1,b1⟩
  · have heA : (normA v).submatrix (takeEmbedding p.toEmbedding 2 hk) (takeEmbedding d 2 hk) =
        (normA v).submatrix (![r,s] : Fin 2→Fin 4) ![0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1]
    have heB : (normB v).submatrix (takeEmbedding d 2 hk) (takeEmbedding p.toEmbedding 2 hk) =
        (normB v).submatrix (![0,1] : Fin 2→Fin 4) ![r,s] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1]
    rw [heA,heB]
    exact ⟨a2,b2⟩
  · have heA : (normA v).submatrix (takeEmbedding p.toEmbedding 3 hk) (takeEmbedding d 3 hk) =
        (normA v).submatrix (![r,s,t] : Fin 3→Fin 4) ![0,1,2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1,p2]
    have heB : (normB v).submatrix (takeEmbedding d 3 hk) (takeEmbedding p.toEmbedding 3 hk) =
        (normB v).submatrix (![0,1,2] : Fin 3→Fin 4) ![r,s,t] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1,p2]
    rw [heA,heB]
    exact ⟨a3,b3⟩
  · have heA : (normA v).submatrix (takeEmbedding p.toEmbedding 4 hk) (takeEmbedding d 4 hk) =
        (normA v).submatrix (![r,s,t,u] : Fin 4→Fin 4) id := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1,p2,p3]
    have heB : (normB v).submatrix (takeEmbedding d 4 hk) (takeEmbedding p.toEmbedding 4 hk) =
        (normB v).submatrix id (![r,s,t,u] : Fin 4→Fin 4) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [takeEmbedding,d,p0,p1,p2,p3]
    rw [heA,heB]
    exact ⟨a4,b4⟩

#print axioms certificate_of_tests_c3
end
end SerialFour.FinalCert
