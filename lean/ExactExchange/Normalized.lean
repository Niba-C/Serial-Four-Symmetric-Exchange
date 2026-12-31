import ExactExchange.Reach
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MatroidGap

variable {R N E K : Type*} [DecidableEq R] [Field K]

def fullA (A : Matrix R N K) (U : Matrix R E K) :
    Matrix R ((R ⊕ N) ⊕ E) K :=
  Matrix.of fun i d =>
    match d with
    | Sum.inl (Sum.inl j) => if i = j then 1 else 0
    | Sum.inl (Sum.inr g) => A i g
    | Sum.inr e => U i e

def fullB (B : Matrix N R K) (V : Matrix E R K) :
    Matrix ((R ⊕ N) ⊕ E) R K :=
  Matrix.of fun d j =>
    match d with
    | Sum.inl (Sum.inl i) => if i = j then 1 else 0
    | Sum.inl (Sum.inr g) => B g j
    | Sum.inr e => V e j

@[simp] theorem fullA_basis (A : Matrix R N K) (U : Matrix R E K)
    (i j : R) : fullA A U i (Sum.inl (Sum.inl j)) = if i = j then 1 else 0 := rfl
@[simp] theorem fullA_other (A : Matrix R N K) (U : Matrix R E K)
    (i : R) (g : N) : fullA A U i (Sum.inl (Sum.inr g)) = A i g := rfl
@[simp] theorem fullA_external (A : Matrix R N K) (U : Matrix R E K)
    (i : R) (e : E) : fullA A U i (Sum.inr e) = U i e := rfl
@[simp] theorem fullB_basis (B : Matrix N R K) (V : Matrix E R K)
    (i j : R) : fullB B V (Sum.inl (Sum.inl i)) j = if i = j then 1 else 0 := rfl
@[simp] theorem fullB_other (B : Matrix N R K) (V : Matrix E R K)
    (g : N) (j : R) : fullB B V (Sum.inl (Sum.inr g)) j = B g j := rfl
@[simp] theorem fullB_external (B : Matrix N R K) (V : Matrix E R K)
    (e : E) (j : R) : fullB B V (Sum.inr e) j = V e j := rfl

def OneExternal (f : R ↪ ((R ⊕ N) ⊕ E)) : Prop :=
  ∃ (i : R) (e : E), f i = Sum.inr e ∧
    ∀ j, j ≠ i → ∃ g : R ⊕ N, f j = Sum.inl g

variable [Fintype R]

def CommonBasis (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (f : R ↪ ((R ⊕ N) ⊕ E)) :
    Prop :=
  ((fullA A U).submatrix id f).det ≠ 0 ∧
    ((fullB B V).submatrix f id).det ≠ 0

def edge (A : Matrix R N K) (B : Matrix N R K) (i j : R) : Prop :=
  ∃ g : N, A i g ≠ 0 ∧ B g j ≠ 0

/-- A shortest source-to-target path, with its distinct nonbasis donor labels. -/
structure ChosenPath (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E) where
  path : ShortPath (edge A B) (fun j => V e j ≠ 0) (fun i => U i e ≠ 0)
  donor : Fin path.n ↪ N
  a_ne : ∀ i : Fin path.n, A (path.vertex i.castSucc) (donor i) ≠ 0
  b_ne : ∀ i : Fin path.n, B (donor i) (path.vertex i.succ) ≠ 0

theorem chosenPath_exists (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E) (i : R)
    (hr : Reach (edge A B) (fun j => V e j ≠ 0) i)
    (hu : U i e ≠ 0) : Nonempty (ChosenPath A B U V e) := by
  classical
  obtain ⟨p⟩ := shortestPath_exists (edge A B) (fun j => V e j ≠ 0)
    (fun i => U i e ≠ 0) ⟨i, hu, hr⟩
  let g : Fin p.n → N := fun j =>
    Classical.choose (p.step j.castSucc j.succ rfl)
  have hga (j : Fin p.n) : A (p.vertex j.castSucc) (g j) ≠ 0 :=
    (Classical.choose_spec (p.step j.castSucc j.succ rfl)).1
  have hgb (j : Fin p.n) : B (g j) (p.vertex j.succ) ≠ 0 :=
    (Classical.choose_spec (p.step j.castSucc j.succ rfl)).2
  refine ⟨{
    path := p
    donor := ⟨g, ?_⟩
    a_ne := hga
    b_ne := hgb }⟩
  intro a b hab
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply p.noShortcut a.castSucc b.succ
    · change a.val + 1 < b.val + 1
      omega
    · exact ⟨g a, hga a, by rw [hab]; exact hgb b⟩
  · apply p.noShortcut b.castSucc a.succ
    · change b.val + 1 < a.val + 1
      omega
    · exact ⟨g b, hga b, by rw [← hab]; exact hgb a⟩

namespace ChosenPath

variable {A : Matrix R N K} {B : Matrix N R K}
  {U : Matrix R E K} {V : Matrix E R K} {e : E}

def nextDonor (p : ChosenPath A B U V e) (i : Fin (p.path.n + 1)) :
    (R ⊕ N) ⊕ E :=
  if hi : i.val < p.path.n then Sum.inl (Sum.inr (p.donor ⟨i.val, hi⟩))
  else Sum.inr e

theorem nextDonor_of_lt (p : ChosenPath A B U V e) (i : Fin (p.path.n + 1))
    (hi : i.val < p.path.n) :
    p.nextDonor i = Sum.inl (Sum.inr (p.donor ⟨i.val, hi⟩)) := by
  simp [nextDonor, hi]

@[simp] theorem nextDonor_last (p : ChosenPath A B U V e) :
    p.nextDonor (Fin.last p.path.n) = Sum.inr e := by
  simp [nextDonor]

theorem nextDonor_injective (p : ChosenPath A B U V e) :
    Function.Injective p.nextDonor := by
  intro i j hij
  apply Fin.ext
  by_cases hi : i.val < p.path.n <;> by_cases hj : j.val < p.path.n
  · have hd : p.donor ⟨i.val, hi⟩ = p.donor ⟨j.val, hj⟩ := by
      simpa [nextDonor, hi, hj] using hij
    exact congrArg (fun x : Fin p.path.n => x.val) (p.donor.injective hd)
  · simp [nextDonor, hi, hj] at hij
  · simp [nextDonor, hi, hj] at hij
  · omega

def Outside (p : ChosenPath A B U V e) :=
  {r : R // r ∉ Set.range p.path.vertex}

noncomputable def pathEquiv (p : ChosenPath A B U V e) :
    (Fin (p.path.n + 1) ⊕ p.Outside) ≃ R :=
  Equiv.ofBijective (Sum.elim p.path.vertex Subtype.val) (by
    constructor
    · intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (p.path.injective hxy)
          | inr r =>
              exact False.elim (r.property ⟨i, hxy⟩)
      | inr r =>
          cases y with
          | inl i =>
              exact False.elim (r.property ⟨i, hxy.symm⟩)
          | inr s => exact congrArg Sum.inr (Subtype.ext hxy)
    · intro r
      classical
      by_cases hr : r ∈ Set.range p.path.vertex
      · obtain ⟨i, hi⟩ := hr
        exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr ⟨r, hr⟩, rfl⟩)

@[simp] theorem pathEquiv_inl (p : ChosenPath A B U V e)
    (i : Fin (p.path.n + 1)) :
    p.pathEquiv (Sum.inl i) = p.path.vertex i := rfl

@[simp] theorem pathEquiv_inr (p : ChosenPath A B U V e)
    (r : p.Outside) : p.pathEquiv (Sum.inr r) = r.val := rfl

def splitDonors (p : ChosenPath A B U V e) :
    (Fin (p.path.n + 1) ⊕ p.Outside) ↪ ((R ⊕ N) ⊕ E) :=
  ⟨Sum.elim p.nextDonor (fun r => Sum.inl (Sum.inl r.val)), by
    intro x y hxy
    cases x with
    | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (p.nextDonor_injective hxy)
        | inr r =>
            change p.nextDonor i = Sum.inl (Sum.inl r.val) at hxy
            by_cases hi : i.val < p.path.n
            <;> simp [nextDonor, hi] at hxy
    | inr r =>
        cases y with
        | inl i =>
            change Sum.inl (Sum.inl r.val) = p.nextDonor i at hxy
            by_cases hi : i.val < p.path.n
            <;> simp [nextDonor, hi] at hxy
        | inr s =>
            have he : r.val = s.val := by
              simpa using hxy
            exact congrArg Sum.inr (Subtype.ext he)⟩

noncomputable def pathBasis (p : ChosenPath A B U V e) :
    R ↪ ((R ⊕ N) ⊕ E) :=
  p.pathEquiv.symm.toEmbedding.trans p.splitDonors

@[simp] theorem pathBasis_path (p : ChosenPath A B U V e)
    (i : Fin (p.path.n + 1)) :
    p.pathBasis (p.path.vertex i) = p.nextDonor i := by
  change p.splitDonors (p.pathEquiv.symm (p.path.vertex i)) = _
  rw [← p.pathEquiv_inl i, Equiv.symm_apply_apply]
  rfl

@[simp] theorem pathBasis_outside (p : ChosenPath A B U V e)
    (r : p.Outside) :
    p.pathBasis r.val = Sum.inl (Sum.inl r.val) := by
  change p.splitDonors (p.pathEquiv.symm r.val) = _
  rw [← p.pathEquiv_inr r, Equiv.symm_apply_apply]
  rfl

theorem pathBasis_oneExternal (p : ChosenPath A B U V e) :
    OneExternal p.pathBasis := by
  refine ⟨p.path.vertex (Fin.last p.path.n), e, by simp, ?_⟩
  intro r hr
  classical
  by_cases h : r ∈ Set.range p.path.vertex
  · obtain ⟨i, rfl⟩ := h
    have hi : i.val < p.path.n := by
      by_contra hle
      have he : i = Fin.last p.path.n := by
        apply Fin.ext
        change i.val = p.path.n
        omega
      exact hr (congrArg p.path.vertex he)
    exact ⟨Sum.inr (p.donor ⟨i.val, hi⟩), by
      rw [p.pathBasis_path, p.nextDonor_of_lt i hi]⟩
  · exact ⟨Sum.inl r, p.pathBasis_outside ⟨r, h⟩⟩

end ChosenPath

/-- Cyclic backward shift of a nonempty finite ordered index set. -/
def prevPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := ⟨if i.val = 0 then n else i.val - 1, by split <;> omega⟩
  invFun i := ⟨if i.val < n then i.val + 1 else 0, by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change (if (if i.val = 0 then n else i.val - 1) < n then
      (if i.val = 0 then n else i.val - 1) + 1 else 0) = i.val
    by_cases hi : i.val = 0
    · simp [hi]
    · have hlt : i.val - 1 < n := by omega
      simp [hi, hlt]
      omega
  right_inv i := by
    apply Fin.ext
    change (if (if i.val < n then i.val + 1 else 0) = 0 then n else
      (if i.val < n then i.val + 1 else 0) - 1) = i.val
    by_cases hi : i.val < n
    · simp [hi]
    · have he : i.val = n := by omega
      simp [hi, he]

@[simp] theorem prevPerm_zero (n : ℕ) :
    prevPerm n (0 : Fin (n + 1)) = Fin.last n := by
  apply Fin.ext
  rfl

theorem prevPerm_succ {n : ℕ} (i : Fin n) :
    prevPerm n i.succ = i.castSucc := by
  apply Fin.ext
  change (if i.val + 1 = 0 then n else (i.val + 1) - 1) = i.val
  simp

#print axioms chosenPath_exists
#print axioms ChosenPath.pathBasis_oneExternal

end MatroidGap
