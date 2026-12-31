import SafeSerialFour.SafeCharFour
import SafeSerialFour.RawRankCut
import ExactExchange.CommonMinor

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

noncomputable section

def OtherLabels (f : R ↪ J) (e : J) := {j : J // j ∉ Set.range f ∧ j ≠ e}

instance otherLabelFinite (f : R ↪ J) (e : J) : Fintype (OtherLabels f e) := by
  classical
  unfold OtherLabels
  infer_instance

instance otherLabelDecEq (f : R ↪ J) (e : J) : DecidableEq (OtherLabels f e) := by
  classical
  unfold OtherLabels
  infer_instance

/-- Actual relabeling of the donor ground by a reference basis, remaining
real donors, and one designated label not already in the basis. -/
def splitChart (f : R ↪ J) (e : J) (he : e ∉ Set.range f) :
    SplitLabels R (OtherLabels f e) ≃ J :=
  Equiv.ofBijective (Sum.elim (Sum.elim f Subtype.val) (fun _ => e)) (by
    constructor
    · intro a b h
      rcases a with (a|a)|a <;> rcases b with (b|b)|b
      · exact congrArg (fun i : R => Sum.inl (Sum.inl i)) (f.injective h)
      · exact False.elim (b.property.1 ⟨a,h⟩)
      · exact False.elim (he ⟨a,h⟩)
      · exact False.elim (a.property.1 ⟨b,h.symm⟩)
      · exact congrArg (fun i : OtherLabels f e => Sum.inl (Sum.inr i)) (Subtype.ext h)
      · exact False.elim (a.property.2 h)
      · exact False.elim (he ⟨b,h.symm⟩)
      · exact False.elim (b.property.2 h.symm)
      · exact congrArg Sum.inr (Subsingleton.elim a b)
    · intro j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨r,hr⟩ := hj
        exact ⟨Sum.inl (Sum.inl r),hr⟩
      · by_cases hje : j = e
        · exact ⟨Sum.inr (),hje.symm⟩
        · exact ⟨Sum.inl (Sum.inr ⟨j,hj,hje⟩),rfl⟩)

@[simp] theorem splitChart_ref (f : R ↪ J) (e : J) (he : e ∉ Set.range f)
    (r : R) : splitChart f e he (refLabel (N := OtherLabels f e) r) = f r := rfl

@[simp] theorem splitChart_ext (f : R ↪ J) (e : J) (he : e ∉ Set.range f) :
    splitChart f e he (Sum.inr ()) = e := rfl

/-- The exact global bilateral-donor usability consequence in an original
rank-four rectangular identity frame. The active-pair theorem is an
explicit hypothesis (not assumed proved elsewhere in this module). No
axiom of matroid intersection is needed: Cauchy--Binet gives a reference
basis, the normalized augmenting-path cut gives the obstruction, and the
Gram trace condition excludes any proper such cut. -/
theorem gram_bilateral_usable [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (e : J) (ha : ∃ i, A i e ≠ 0) (hb : ∃ j, B e j ≠ 0) :
    ∃ f : Fin 4 ↪ J, (A.submatrix id f).det ≠ 0 ∧
      (B.submatrix f id).det ≠ 0 ∧ e ∈ Set.range f := by
  classical
  obtain ⟨f,hA,hB⟩ := common_minor_of_det_mul_ne_zero A B
    (by rw [hAB,Matrix.det_one]; exact one_ne_zero)
  by_cases he : e ∈ Set.range f
  · exact ⟨f,hA,hB,he⟩
  let q := splitChart f e he
  let A' := A.submatrix id q
  let B' := B.submatrix q id
  have hAB' : A' * B' = 1 := by
    have h := Matrix.submatrix_mul A B id q id q.bijective
    exact h.symm.trans (by rw [hAB]; rfl)
  have hBA' : B' * A' = (B*A).submatrix q q :=
    (Matrix.submatrix_mul B A q id q Function.bijective_id).symm
  have hPair' : ∀ g h, (B'*A') g g ≠ 0 → (B'*A') h h ≠ 0 →
      pairTerm (B'*A') g h = 0 := by
    intro g h hg hh
    rw [hBA'] at hg hh ⊢
    exact hPair (q g) (q h) hg hh
  have hA' : (A'.submatrix id (refLabel (N := OtherLabels f e))).det ≠ 0 := hA
  have hB' : (B'.submatrix (refLabel (N := OtherLabels f e)) id).det ≠ 0 := hB
  have ha' : ∃ i, A' i (Sum.inr ()) ≠ 0 := ha
  have hb' : ∃ i, B' (Sum.inr ()) i ≠ 0 := hb
  obtain ⟨g,huse,hg⟩ :=
    split_gram_bilateral_usable A' B' hAB' hPair' hA' hB' ha' hb'
  obtain ⟨r,hr,_⟩ := huse
  refine ⟨g.trans q.toEmbedding,hg.1,hg.2,?_⟩
  exact ⟨r,by change q (g r) = e; rw [hr]; rfl⟩

#print axioms splitChart
#print axioms gram_bilateral_usable

end
end SafeSerialFour
