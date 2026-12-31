import SafeSerialFour.SafeCharFour
import SafeSerialFour.ProjectionBorder
import ExactExchange.CommonMinor

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable section

def principal (P : Matrix J J K) (S : Finset J) : Matrix ↥S ↥S K :=
  P.submatrix Subtype.val Subtype.val

def complement (S : Finset J) : Finset J := Finset.univ \ S

@[simp] theorem mem_complement {S : Finset J} {j : J} :
    j ∈ complement S ↔ j ∉ S := by simp [complement]

/-- Split the original finite label type into a selected subset and its
literal complement. -/
def splitEquiv (S : Finset J) : (↥S ⊕ ↥(complement S)) ≃ J :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext h)
        | inr b =>
          change (a : J) = (b : J) at h
          exact False.elim ((mem_complement.mp b.property) (h ▸ a.property))
      | inr a =>
        cases b with
        | inl b =>
          change (a : J) = (b : J) at h
          exact False.elim ((mem_complement.mp a.property) (h.symm ▸ b.property))
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases hj : j ∈ S
      · exact ⟨Sum.inl ⟨j,hj⟩,rfl⟩
      · exact ⟨Sum.inr ⟨j,mem_complement.mpr hj⟩,rfl⟩)

@[simp] theorem splitEquiv_inl (S : Finset J) (i : ↥S) :
    splitEquiv S (Sum.inl i) = i.val := rfl

@[simp] theorem splitEquiv_inr (S : Finset J) (i : ↥(complement S)) :
    splitEquiv S (Sum.inr i) = i.val := rfl

/-- Actual insertion of one new label reindexes the bordered matrix. -/
def insertEquiv (S : Finset J) (r : ↥(complement S)) :
    (↥S ⊕ Fin 1) ≃ ↥(insert r.val S) :=
  Equiv.ofBijective
    (Sum.elim (fun i : ↥S => ⟨i.val,Finset.mem_insert_of_mem i.property⟩)
      (fun _ : Fin 1 => ⟨r.val,Finset.mem_insert_self _ _⟩))
    (by
      constructor
      · intro a b h
        have hnot := mem_complement.mp r.property
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            exact congrArg Sum.inl (Subtype.ext (congrArg (fun c : ↥(insert r.val S) => (c : J)) h))
          | inr b =>
            exact False.elim (hnot ((congrArg (fun c : ↥(insert r.val S) => (c : J)) h) ▸ a.property))
        | inr a =>
          cases b with
          | inl b =>
            exact False.elim (hnot ((congrArg (fun c : ↥(insert r.val S) => (c : J)) h).symm ▸ b.property))
          | inr b =>
            exact congrArg Sum.inr (Subsingleton.elim a b)
      · intro j
        rcases Finset.mem_insert.mp j.property with h | h
        · exact ⟨Sum.inr 0,Subtype.ext h.symm⟩
        · exact ⟨Sum.inl ⟨j.val,h⟩,Subtype.ext rfl⟩)

def upperRight (P : Matrix J J K) (S : Finset J) :
    Matrix ↥S ↥(complement S) K := P.submatrix Subtype.val Subtype.val
def lowerLeft (P : Matrix J J K) (S : Finset J) :
    Matrix ↥(complement S) ↥S K := P.submatrix Subtype.val Subtype.val

theorem split_blocks (P : Matrix J J K) (S : Finset J) :
    Matrix.fromBlocks (principal P S) (upperRight P S)
      (lowerLeft P S) (principal P (complement S)) =
      P.submatrix (splitEquiv S) (splitEquiv S) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem insert_border_det (P : Matrix J J K) (S : Finset J)
    (r : ↥(complement S)) :
    (border (principal P S) (upperRight P S) (lowerLeft P S)
      (principal P (complement S)) r).det =
      (principal P (insert r.val S)).det := by
  have he : border (principal P S) (upperRight P S) (lowerLeft P S)
      (principal P (complement S)) r =
      (principal P (insert r.val S)).submatrix (insertEquiv S r) (insertEquiv S r) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he,Matrix.det_submatrix_equiv_self]

/-- Principal-minor extension, on literal donor subsets. The nonzero
trace difference guarantees a genuinely larger nonsingular principal
submatrix, not just a nonzero sum of coefficients. -/
theorem exists_principal_insert (P : Matrix J J K) (hP : P * P = P)
    (S : Finset J) (hS : (principal P S).det ≠ 0)
    (htr : P.trace - (S.card : K) ≠ 0) :
    ∃ j : J, j ∉ S ∧ (principal P (insert j S)).det ≠ 0 := by
  classical
  let C := principal P S
  let E := upperRight P S
  let F := lowerLeft P S
  let G := principal P (complement S)
  let e := splitEquiv S
  letI : Invertible C := Matrix.invertibleOfIsUnitDet C
    (isUnit_iff_ne_zero.mpr hS)
  have hsplit : Matrix.fromBlocks C E F G = P.submatrix e e := split_blocks P S
  have hp : Matrix.fromBlocks C E F G * Matrix.fromBlocks C E F G =
      Matrix.fromBlocks C E F G := by
    rw [hsplit, ← Matrix.submatrix_mul P P e e e e.bijective, hP]
  have ht : (P.submatrix e e).trace = P.trace := by
    change ∑ i, P (e i) (e i) = ∑ j, P j j
    exact Fintype.sum_equiv e (fun i => P (e i) (e i)) (fun j => P j j)
      (fun i => rfl)
  have hs := border_sum C E F G hp
  rw [hsplit,ht,Fintype.card_coe] at hs
  by_contra hn
  apply mul_ne_zero hS htr
  rw [← hs]
  apply Finset.sum_eq_zero
  intro r _
  by_contra hrr
  apply hn
  refine ⟨r.val,mem_complement.mp r.property,?_⟩
  simpa only [C,E,F,G, insert_border_det] using hrr

/-- For the rank-four projection, extend a nonzero principal subset of
cardinality less than four by a new literal donor. -/
theorem gram_principal_insert [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (S : Finset J) (hS : (principal (B * A) S).det ≠ 0) (hk : S.card < 4) :
    ∃ j : J, j ∉ S ∧ (principal (B * A) (insert j S)).det ≠ 0 := by
  apply exists_principal_insert (B * A) (gram_idempotent A B hAB) S hS
  rw [gram_trace A B hAB]
  apply sub_ne_zero.mpr
  intro h
  have he : (4 : ℕ) = S.card :=
    (SafeCharFour.natCast_inj_le_four (K:=K) (a:=4) (b:=S.card)
      (by decide) (by omega)).mp (by exact h)
  omega

/-- Extend a nonzero principal subset to a literal four-donor endpoint.
The argument is finite induction using actual new labels. -/
theorem gram_principal_extend [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (S : Finset J) (hS : (principal (B * A) S).det ≠ 0) (hk : S.card ≤ 4) :
    ∃ T : Finset J, S ⊆ T ∧ T.card = 4 ∧ (principal (B * A) T).det ≠ 0 := by
  generalize hd : 4 - S.card = d
  induction d generalizing S with
  | zero =>
    exact ⟨S, fun _ h => h, by omega, hS⟩
  | succ d ih =>
    obtain ⟨j,hj,hjdet⟩ := gram_principal_insert A B hAB S hS (by omega)
    have hcard : (insert j S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hj
    obtain ⟨T,hsub,hTc,hTd⟩ :=
      ih (insert j S) hjdet (by omega) (by omega)
    exact ⟨T,fun i hi => hsub (Finset.mem_insert_of_mem hi),hTc,hTd⟩

/-- A nonzero principal donor minor supplies an actual feasible paired row
minor, using the prior Cauchy--Binet existence theorem. -/
theorem principal_common_rows
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (S : Finset J) (hS : (principal (B * A) S).det ≠ 0) :
    ∃ f : ↥S ↪ Fin 4,
      (A.submatrix f (Subtype.val : ↥S → J)).det ≠ 0 ∧
      (B.submatrix (Subtype.val : ↥S → J) f).det ≠ 0 := by
  have he : (B.submatrix Subtype.val id : Matrix ↥S (Fin 4) K) *
      (A.submatrix id Subtype.val : Matrix (Fin 4) ↥S K) = principal (B * A) S := by
    exact (Matrix.submatrix_mul B A Subtype.val id Subtype.val Function.bijective_id).symm
  have hn : ((B.submatrix Subtype.val id : Matrix ↥S (Fin 4) K) *
      (A.submatrix id Subtype.val : Matrix (Fin 4) ↥S K)).det ≠ 0 := by
    simpa only [he] using hS
  obtain ⟨f,hb,ha⟩ := MatroidGap.common_minor_of_det_mul_ne_zero _ _ hn
  exact ⟨f,ha,hb⟩

#print axioms split_blocks
#print axioms insert_border_det
#print axioms exists_principal_insert
#print axioms gram_principal_insert
#print axioms gram_principal_extend
#print axioms principal_common_rows

end
end SafeSerialFour
