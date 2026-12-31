import SafeSerialFour.ProjectionActual
import SafeSerialFour.TracedRank

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J R : Type} [Field K] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- Repeated-label triple determinants vanish identically. -/
theorem tripleTerm_repeat (P : Matrix J J K) (i j k : J)
    (h : i=j ∨ i=k ∨ j=k) : tripleTerm P i j k = 0 := by
  rcases h with h|h|h
  · subst j
    unfold tripleTerm
    ring
  · subst k
    unfold tripleTerm
    ring
  · subst k
    unfold tripleTerm
    ring

/-- Actual principal subset for three distinct labels and its literal
three-coordinate determinant. -/
theorem tripleTerm_principal (P : Matrix J J K) (g h l : J)
    (hgh : g ≠ h) (hgl : g ≠ l) (hhl : h ≠ l) :
    (principal P {g,h,l}).det = tripleTerm P g h l := by
  classical
  let S : Finset J := {g,h,l}
  let f : Fin 3 → ↥S := ![⟨g,by simp [S]⟩,⟨h,by simp [S]⟩,⟨l,by simp [S]⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f,hgh,hgl,hhl]
    · intro x
      have hx := x.property
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext h.symm⟩
      · exact ⟨2,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective f hf
  have he : (principal P S).submatrix e e =
      P.submatrix (![g,h,l] : Fin 3 → J) ![g,h,l] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← tripleTerm_det,← he,Matrix.det_submatrix_equiv_self]

/-- Pair-term polynomial as the literal two-label principal determinant. -/
theorem pairTerm_principal (P : Matrix J J K) (g h : J) (hne : g ≠ h) :
    (principal P {g,h}).det = pairTerm P g h := by
  classical
  let S : Finset J := {g,h}
  let f : Fin 2 → ↥S := ![⟨g,by simp [S]⟩,⟨h,by simp [S]⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f,hne]
    · intro x
      have hx := x.property
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective f hf
  have he : (principal P S).submatrix e e =
      P.submatrix (![g,h] : Fin 2 → J) ![g,h] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  calc
    (principal P {g,h}).det = ((principal P S).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = _ := by rw [he,Matrix.det_fin_two]; rfl

/-- In a rank-four factorized Gram matrix, every actual principal subset
has matrix rank at most four. -/
theorem gram_principal_rank_le_four (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (S : Finset J) : (principal (B*A) S).rank ≤ 4 := by
  have he : (principal (B*A) S) =
      (rowBlock B S) * (columnBlock A S) := by
    exact Matrix.submatrix_mul B A Subtype.val id Subtype.val Function.bijective_id
  rw [he]
  have hh := (Matrix.rank_mul_le_left (rowBlock B S) (columnBlock A S)).trans
    (Matrix.rank_le_card_width (rowBlock B S))
  simpa using hh

theorem gram_principal_zero_of_large (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (S : Finset J) (hS : 4 < S.card) : (principal (B*A) S).det = 0 := by
  by_contra hn
  have h := Matrix.rank_of_det_ne_zero hn
  rw [Fintype.card_coe] at h
  have hle := gram_principal_rank_le_four A B S
  omega

/-- The single nonzero term in a determinant expansion is enough for
nonsingularity, even if some rows have other nonzero entries. -/
theorem det_nonzero_of_unique_perm (M : Matrix R R K) (σ : Equiv.Perm R)
    (ha : ∀ i, M (σ i) i ≠ 0)
    (hz : ∀ ρ : Equiv.Perm R, ρ ≠ σ → ∃ i, M (ρ i) i = 0) :
    M.det ≠ 0 := by
  classical
  rw [Matrix.det_apply]
  have he : (∑ ρ : Equiv.Perm R, Equiv.Perm.sign ρ • ∏ i, M (ρ i) i) =
      Equiv.Perm.sign σ • ∏ i, M (σ i) i := by
    apply Finset.sum_eq_single σ
    · intro ρ _ hne
      obtain ⟨i,hi⟩ := hz ρ hne
      have hp : (∏ j, M (ρ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hp,smul_zero]
    · simp
  rw [he]
  have hp : (∏ i, M (σ i) i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  intro hn
  have hh := congrArg (fun x : K => (Equiv.Perm.sign σ)⁻¹ • x) hn
  exact hp (by simpa only [inv_smul_smul,smul_zero] using hh)

/-- A matrix whose only possible nonzero entries form one permutation
support is nonsingular whenever all these entries are nonzero. -/
theorem permutation_support_det_nonzero (M : Matrix R R K) (σ : Equiv.Perm R)
    (ha : ∀ i, M (σ i) i ≠ 0)
    (hz : ∀ i j, i ≠ σ j → M i j = 0) : M.det ≠ 0 := by
  apply det_nonzero_of_unique_perm M σ ha
  intro ρ hne
  have he : ∃ i, ρ i ≠ σ i := by
    by_contra hn
    push_neg at hn
    exact hne (Equiv.ext hn)
  obtain ⟨i,hi⟩ := he
  exact ⟨i,hz _ _ hi⟩

/-- On an active donor subset, the checked principal layers 2,3,4 suffice
for all larger layers: rank four itself excludes larger nonsingular
principals. -/
theorem active_principals_zero_of_layers (A : Matrix (Fin 4) J K)
    (B : Matrix J (Fin 4) K) (Act : Finset J)
    (hLayer : ∀ S : Finset J, S ⊆ Act → 2 ≤ S.card → S.card ≤ 4 →
      (principal (B*A) S).det = 0) :
    ∀ S : Finset J, S ⊆ Act → 2 ≤ S.card → (principal (B*A) S).det = 0 := by
  intro S hS hcard
  by_cases hle : S.card ≤ 4
  · exact hLayer S hS hcard hle
  · exact gram_principal_zero_of_large A B S (by omega)

#print axioms tripleTerm_repeat
#print axioms tripleTerm_principal
#print axioms pairTerm_principal
#print axioms gram_principal_rank_le_four
#print axioms gram_principal_zero_of_large
#print axioms det_nonzero_of_unique_perm
#print axioms permutation_support_det_nonzero
#print axioms active_principals_zero_of_layers

end SafeSerialFour
