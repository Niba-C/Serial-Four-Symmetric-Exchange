import SafeSerialFour.PermSupport

open Matrix
namespace SafeSerialFour
noncomputable section
variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]

/-- Row-to-column permutation support, allowing one extra diagonal
entry at x. That entry cannot occur in a nonzero determinant term
because the original successor column still needs row x. -/
theorem det_perm_with_one_extra (M : Matrix R R K) (σ : Equiv.Perm R)
    (x : R) (hx : σ x≠x)
    (hMain : ∀ i,M i (σ i)≠0)
    (hAllow : ∀ i j,M i j≠0 → σ i=j ∨ (i=x∧j=x)) : M.det≠0 := by
  apply det_nonzero_of_unique_perm M σ.symm
  · intro i
    simpa using hMain (σ.symm i)
  · intro ρ hne
    by_contra hn
    push_neg at hn
    have hForce (j : R) : ρ j=σ.symm j := by
      rcases hAllow (ρ j) j (hn j) with he|⟨hi,hj⟩
      · exact σ.apply_eq_iff_eq_symm_apply.mp he
      · have he : ρ (σ x)=x := by
          rcases hAllow (ρ (σ x)) (σ x) (hn (σ x)) with ha|hb
          · exact σ.injective ha
          · exact False.elim (hx hb.2)
        exact False.elim (hx ((ρ.injective (he.trans hi.symm)).trans hj))
    exact hne (Equiv.ext hForce)

/-- The two traced rows may have arbitrary entries within their own
2×2 block, but one of them has its forced successor outside and one
of them its forced predecessor outside. Hence the only remaining
allowed traced-to-traced edge is the prescribed actual permutation edge. -/
theorem det_perm_with_two_extra (M : Matrix R R K) (σ : Equiv.Perm R)
    (x y : R) (hxy : x≠y) (hxy' : σ y=x)
    (hx : σ x≠x) (hx' : σ x≠y)
    (hy : σ.symm y≠x) (hy' : σ.symm y≠y)
    (hMain : ∀ i,M i (σ i)≠0)
    (hAllow : ∀ i j,M i j≠0 → σ i=j ∨ ((i=x∨i=y)∧(j=x∨j=y))) :
    M.det≠0 := by
  apply det_nonzero_of_unique_perm M σ.symm
  · intro i
    simpa using hMain (σ.symm i)
  · intro ρ hne
    by_contra hn
    push_neg at hn
    have hρx : ρ (σ x)=x := by
      rcases hAllow (ρ (σ x)) (σ x) (hn (σ x)) with ha|hb
      · exact σ.injective ha
      · exact False.elim (hb.2.elim hx hx')
    have hρy : ρ y=σ.symm y := by
      obtain ⟨j,hj⟩ := ρ.surjective (σ.symm y)
      rcases hAllow (ρ j) j (hn j) with ha|hb
      · rw [hj,σ.apply_symm_apply] at ha
        exact ha ▸ hj
      · exact False.elim ((hj ▸ hb.1).elim hy hy')
    have hForce (j : R) : ρ j=σ.symm j := by
      rcases hAllow (ρ j) j (hn j) with he|⟨hi,hj⟩
      · exact σ.apply_eq_iff_eq_symm_apply.mp he
      · rcases hi with hi|hi
        · exact False.elim (hj.elim
            (fun he=>hx ((ρ.injective (hρx.trans hi.symm)).trans he))
            (fun he=>hx' ((ρ.injective (hρx.trans hi.symm)).trans he)))
        · rcases hj with hj|hj
          · exact σ.apply_eq_iff_eq_symm_apply.mp (by rw [hi,hxy',hj])
          · exact False.elim (hy' (hρy.symm.trans (hj ▸ hi)))
    exact hne (Equiv.ext hForce)

end

variable {K J R : Type} [Field K] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- Translate a determinant on an arbitrary literal injected donor
indexing into the corresponding actual principal finset; all layers
of size ≥2 can then be applied without ordering assumptions. -/
theorem injected_principal_zero (P : Matrix J J K) (Act : Finset J)
    (hZero : ∀ S : Finset J,S⊆Act→2≤S.card→(principal P S).det=0)
    (f : R↪J) (hf : ∀i,f i∈Act) (hcard : 2≤Fintype.card R) :
    (P.submatrix f f).det=0 := by
  classical
  let S := Finset.univ.map f
  have hs : S⊆Act := by intro d hd; obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hd; exact hf i
  have hc : S.card=Fintype.card R := by simp [S]
  let e₀ : R→↥S := fun i=>⟨f i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have he : Function.Bijective e₀ := by
    constructor
    · intro i j hh
      exact f.injective (congrArg Subtype.val hh)
    · intro d
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp d.property
      exact ⟨i,Subtype.ext hi⟩
  let e : R≃↥S := Equiv.ofBijective e₀ he
  have hDet : ((principal P S).submatrix e e).det=(principal P S).det :=
    Matrix.det_submatrix_equiv_self e _
  change (P.submatrix f f).det=(principal P S).det at hDet
  rw [hDet,hZero S hs (hc.symm ▸ hcard)]

#print axioms det_perm_with_one_extra
#print axioms det_perm_with_two_extra
#print axioms injected_principal_zero
end SafeSerialFour
