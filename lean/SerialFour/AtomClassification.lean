import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.OppositePartner

open scoped BigOperators Matrix

namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Distinct atoms of a minimum failure cannot be proportional. -/
theorem minimum_proportional_eq (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g h : J} (c : K)
    (hp : donorAtom A B h = c • donorAtom A B g) : h = g := by
  classical
  by_contra hne
  let w : J → K := fun j => (if j = h then 1 else 0) - (if j = g then c else 0)
  have h₁ : (∑ j : J, (if j = h then (1 : K) else 0) • donorAtom A B j) =
      donorAtom A B h := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have h₂ : (∑ j : J, (if j = g then c else 0) • donorAtom A B j) =
      c • donorAtom A B g := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hs : ∑ j : J, w j • donorAtom A B j = 0 := by
    simp only [w,sub_smul,Finset.sum_sub_distrib,h₁,h₂,hp,sub_self]
  have hzero := (Fintype.linearIndependent_iff.mp
    (minimum_atoms_independent A B hMin)) w hs h
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [w,hne] using hzero)

/-- Two nonzero Gram partners of a fixed multiply-active atom must agree:
the two extra coordinates and their orientation are determined by the
fixed atom, so the partner atoms are proportional. -/
theorem opposite_partner_unique (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g h₁ h₂ : J} {r s : Fin 4}
    (p₁ : OppositePartner A B g h₁ r s)
    (p₂ : OppositePartner A B g h₂ r s) : h₁ = h₂ := by
  obtain ⟨i,j,hij,hir,his,hjr,hjs,hAg,hBg,hAg',hBg',hA₁,hB₁,hAp₁,hBp₁,hall⟩ := p₁.witness
  obtain ⟨i',j',hij',hir',his',hjr',hjs',hAg₂,hBg₂,hAg₂',hBg₂',hA₂,hB₂,hAp₂,hBp₂,hall'⟩ := p₂.witness
  have hie : i' = i := by
    rcases hall i' with h|h|h|h
    · exact False.elim (hir' h)
    · exact False.elim (his' h)
    · exact h
    · exact False.elim (hAg₂ (h.symm ▸ hAg'))
  have hje : j' = j := by
    rcases hall j' with h|h|h|h
    · exact False.elim (hjr' h)
    · exact False.elim (hjs' h)
    · exact False.elim (hBg₂' (h.symm ▸ hBg))
    · exact h
  subst i'
  subst j'
  let c := (A j h₁ * B h₁ i) / (A j h₂ * B h₂ i)
  apply minimum_proportional_eq A B hMin c
  ext x y
  change A x h₁ * B h₁ y = c * (A x h₂ * B h₂ y)
  by_cases hx : x = j
  · subst x
    by_cases hy : y = i
    · subst y
      dsimp [c]
      field_simp [hA₂,hB₂]
    · rw [hBp₁ y hy,hBp₂ y hy]
      simp
  · rw [hAp₁ x hx,hAp₂ x hx]
    simp

/-- Exact unique nonzero pair partner for a multiply-active donor in
a minimum failure, conditional on the senior reachable-pair input. -/
theorem multiply_active_partner_unique [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (hReach : ReachAtMostOneA A B)
    {g d₁ d₂ : J} {r s : Fin 4} (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (h₁ : pairTerm (B*A) g d₁ ≠ 0) (h₂ : pairTerm (B*A) g d₂ ≠ 0) :
    d₁ = d₂ :=
  opposite_partner_unique A B hMin (g := g) (h₁ := d₁) (h₂ := d₂) (r := r) (s := s)
    (opposite_partner A B hReach (g := g) (h := d₁) hrs hr hs h₁)
    (opposite_partner A B hReach (g := g) (h := d₂) hrs hr hs h₂)

/-- A trace-zero active atom has at least two different active rows. -/
theorem zero_trace_two_active (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (ht : (B*A) g g = 0) (ha : ∃ i, A i g * B g i ≠ 0) :
    ∃ r s : Fin 4, r ≠ s ∧ A r g * B g r ≠ 0 ∧ A s g * B g s ≠ 0 := by
  obtain ⟨r,hr⟩ := ha
  have hsum : ∑ i, A i g * B g i = 0 := by
    have he : (∑ i, A i g * B g i) = (B*A) g g := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact he.trans ht
  obtain ⟨s,hne,hs⟩ :=
    PairData.second_nonzero_of_zero_sum (fun i => A i g * B g i) hsum hr
  exact ⟨r,s,Ne.symm hne,hr,hs⟩

/-- The all-partners vanishing theorem for active trace-zero atoms O,
including inactive partners. This is strictly stronger than the
active-pair vanishing premise alone. -/
theorem zero_trace_active_all_pair_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (hReach : ReachAtMostOneA A B)
    (g : J) (ht : (B*A) g g = 0) (ha : ∃ i, A i g * B g i ≠ 0) :
    ∀ h : J, pairTerm (B*A) g h = 0 := by
  classical
  obtain ⟨r,s,hrs,hr,hs⟩ := zero_trace_two_active A B g ht ha
  intro h
  by_contra hn
  have hsum := gram_pairTerm_sum A B hMin.1 g
  have he : ∑ d : J, pairTerm (B*A) g d = pairTerm (B*A) g h := by
    apply Finset.sum_eq_single h
    · intro d _ hd
      by_contra hnd
      exact hd (multiply_active_partner_unique A B hMin hReach hrs hr hs hnd hn)
    · simp
  rw [he,ht,mul_zero] at hsum
  exact hn hsum

#print axioms minimum_proportional_eq
#print axioms opposite_partner_unique
#print axioms multiply_active_partner_unique
#print axioms zero_trace_two_active
#print axioms zero_trace_active_all_pair_zero

end SerialFour
