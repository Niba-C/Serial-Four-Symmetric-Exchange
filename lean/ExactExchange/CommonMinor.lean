import ExactExchange.CauchyBinet

namespace MatroidGap
noncomputable section

variable {K R D : Type*} [Field K] [Fintype R] [DecidableEq R]
    [Fintype D]

/-- A nonsingular rectangular product has one common full-size
donor minor whose two determinants are genuinely nonzero.
This is Cauchy--Binet existence, valid in every field. -/
theorem common_minor_of_det_mul_ne_zero
    (A : Matrix R D K) (B : Matrix D R K) (h : (A * B).det ≠ 0) :
    ∃ f : R ↪ D, (A.submatrix id f).det ≠ 0 ∧
      (B.submatrix f id).det ≠ 0 := by
  classical
  letI : LinearOrder D := LinearOrder.lift'
    (Fintype.equivFin D) (Fintype.equivFin D).injective
  let e := Fintype.equivFin R
  have hsum := Matrix.det_mul_eq_sum_powersetCard_of_equiv e A B
  obtain ⟨S,hS⟩ : ∃ S : Set.powersetCard D (Fintype.card R),
      (A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S ∘ e)).det *
        (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S ∘ e) id).det ≠ 0 := by
    by_contra hn
    apply h
    rw [hsum]
    apply Finset.sum_eq_zero
    intro S _
    by_contra hs
    exact hn ⟨S,hs⟩
  let f : R ↪ D :=
    ⟨Set.powersetCard.ofFinEmbEquiv.symm S ∘ e,
      (Set.powersetCard.ofFinEmbEquiv.symm S).injective.comp e.injective⟩
  exact ⟨f, (mul_ne_zero_iff.mp hS).1, (mul_ne_zero_iff.mp hS).2⟩

end
end MatroidGap

#print axioms MatroidGap.common_minor_of_det_mul_ne_zero
