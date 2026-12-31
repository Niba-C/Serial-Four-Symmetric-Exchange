import ExactExchange.Normalized
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

open scoped BigOperators Matrix

namespace MatroidGap

variable {I F G K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]

/-- Literal embedding of two disjoint sets of donor labels. -/
def donorEmbedding (Fs : Finset F) (Gs : Finset G) :
    (↥Fs ⊕ ↥Gs) ↪ (F ⊕ G) :=
  ⟨Sum.map Subtype.val Subtype.val, by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr y => simp at h
    | inr x =>
      cases y with
      | inl y => simp at h
      | inr y => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))⟩

@[simp] theorem donorEmbedding_inl (Fs : Finset F) (Gs : Finset G) (f : ↥Fs) :
    donorEmbedding Fs Gs (Sum.inl f) = Sum.inl f.val := rfl

@[simp] theorem donorEmbedding_inr (Fs : Finset F) (Gs : Finset G) (g : ↥Gs) :
    donorEmbedding Fs Gs (Sum.inr g) = Sum.inr g.val := rfl

/-- An actual two-sided exchange, expressed by the two nonsingular minors.
The selected target coordinates are injective; the selected donors are
the literal finite subsets of the two disjoint donor types. -/
def Attained (A : Matrix I (F ⊕ G) K) (B : Matrix (F ⊕ G) I K)
    (q : ℕ) : Prop :=
  ∃ (Fs : Finset F) (Gs : Finset G) (t : (↥Fs ⊕ ↥Gs) ↪ I),
    Gs.card = q ∧
    (A.submatrix t (donorEmbedding Fs Gs)).det ≠ 0 ∧
    (B.submatrix (donorEmbedding Fs Gs) t).det ≠ 0

/-- Convert a genuine common pair of minors with any finite indexing type
to the literal selected-donor-set definition. -/
theorem attained_of_injections {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix I (F ⊕ G) K) (B : Matrix (F ⊕ G) I K)
    (t : W ↪ I) (d : W ↪ (F ⊕ G)) (Gs : Finset G)
    (hGs : ∀ g, g ∈ Gs ↔ ∃ w : W, d w = Sum.inr g)
    (ha : (A.submatrix t d).det ≠ 0)
    (hb : (B.submatrix d t).det ≠ 0) :
    Attained A B Gs.card := by
  classical
  let Fs : Finset F := Finset.univ.filter fun f => ∃ w : W, d w = Sum.inl f
  have hFs (f : F) : f ∈ Fs ↔ ∃ w : W, d w = Sum.inl f := by simp [Fs]
  let m : W → (↥Fs ⊕ ↥Gs) := fun w =>
    match h : d w with
    | Sum.inl f => Sum.inl ⟨f, (hFs f).2 ⟨w,h⟩⟩
    | Sum.inr g => Sum.inr ⟨g, (hGs g).2 ⟨w,h⟩⟩
  have hm (w : W) : donorEmbedding Fs Gs (m w) = d w := by
    unfold m
    split <;> simp_all
  have he : Function.Bijective m := by
    constructor
    · intro x y h
      apply d.injective
      rw [← hm x, ← hm y, h]
    · intro x
      cases x with
      | inl f =>
        obtain ⟨w, hw⟩ := (hFs f.val).1 f.property
        refine ⟨w, (donorEmbedding Fs Gs).injective ?_⟩
        simpa [hm] using hw
      | inr g =>
        obtain ⟨w, hw⟩ := (hGs g.val).1 g.property
        refine ⟨w, (donorEmbedding Fs Gs).injective ?_⟩
        simpa [hm] using hw
  let e : W ≃ (↥Fs ⊕ ↥Gs) := Equiv.ofBijective m he
  let t' := e.symm.toEmbedding.trans t
  have hd (z : ↥Fs ⊕ ↥Gs) : d (e.symm z) = donorEmbedding Fs Gs z := by
    rw [← hm]
    change donorEmbedding Fs Gs (e (e.symm z)) = _
    rw [e.apply_symm_apply]
  have haeq : A.submatrix t' (donorEmbedding Fs Gs) =
      (A.submatrix t d).submatrix e.symm e.symm := by
    ext x y
    change A (t (e.symm x)) (donorEmbedding Fs Gs y) =
      A (t (e.symm x)) (d (e.symm y))
    rw [hd]
  have hbeq : B.submatrix (donorEmbedding Fs Gs) t' =
      (B.submatrix d t).submatrix e.symm e.symm := by
    ext x y
    change B (donorEmbedding Fs Gs x) (t (e.symm y)) =
      B (d (e.symm x)) (t (e.symm y))
    rw [hd]
  refine ⟨Fs,Gs,t',rfl,?_ ,?_⟩
  · rw [haeq, Matrix.det_submatrix_equiv_self]
    exact ha
  · rw [hbeq, Matrix.det_submatrix_equiv_self]
    exact hb

#print axioms attained_of_injections

end MatroidGap
