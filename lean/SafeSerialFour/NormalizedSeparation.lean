import ExactExchange.Augment
import Mathlib.Data.Fintype.Sum

/-! Coordinate separation for a forbidden external label in a normalized
paired common-basis chart. There is no rank, characteristic-zero, or
aggregate-matrix assumption in this section. -/

namespace SafeSerialFour

open MatroidGap

variable {K R N E : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N]

def UsesExternal (e : E) (f : R ↪ ((R ⊕ N) ⊕ E)) : Prop :=
  ∃ i : R, f i = Sum.inr e ∧
    ∀ j, j ≠ i → ∃ d : R ⊕ N, f j = Sum.inl d

/-- A fixed-label version of the earlier one-external augmentation theorem. -/
theorem reached_zero_of_forbidden (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      UsesExternal e f → ¬ CommonBasis A B U V f)
    (i : R) (hi : Reach (edge A B) (fun j => V e j ≠ 0) i) :
    U i e = 0 := by
  by_contra hu
  obtain ⟨p⟩ := chosenPath_exists A B U V e i hi hu
  have huse : UsesExternal e p.pathBasis := by
    refine ⟨p.path.vertex (Fin.last p.path.n), ?_, ?_⟩
    · rw [p.pathBasis_path, p.nextDonor_last]
    · intro r hr
      classical
      by_cases h : r ∈ Set.range p.path.vertex
      · obtain ⟨j, rfl⟩ := h
        have hj : j.val < p.path.n := by
          by_contra hn
          have he : j = Fin.last p.path.n := by
            apply Fin.ext
            change j.val = p.path.n
            omega
          exact hr (congrArg p.path.vertex he)
        exact ⟨Sum.inr (p.donor ⟨j.val,hj⟩), by
          rw [p.pathBasis_path,p.nextDonor_of_lt j hj]⟩
      · exact ⟨Sum.inl r,p.pathBasis_outside ⟨r,h⟩⟩
  exact hNo p.pathBasis huse p.pathBasis_common

/-- If the common-basis chart admits no basis using the chosen external
label and otherwise only real donors, then there is a coordinate separator
I and a real-donor partition S, S-complement. On S the column factors vanish
on I; off S the row factors vanish outside I. The external label itself
satisfies both vanishing conditions. The reference identity labels lie on
their forced sides, so both coordinate support spaces are saturated by
reference basis vectors. -/
theorem normalized_separation (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      UsesExternal e f → ¬ CommonBasis A B U V f) :
    ∃ I : Finset R, ∃ S : Finset (R ⊕ N),
      (∀ i : R, Sum.inl i ∈ S ↔ i ∉ I) ∧
      (∀ d ∈ S, ∀ i ∈ I, fullA A U i (Sum.inl d) = 0) ∧
      (∀ d ∉ S, ∀ i ∉ I, fullB B V (Sum.inl d) i = 0) ∧
      (∀ i ∈ I, U i e = 0) ∧
      (∀ i ∉ I, V e i = 0) := by
  classical
  let I : Finset R := Finset.univ.filter
    (fun i => Reach (edge A B) (fun j => V e j ≠ 0) i)
  have hI (i : R) : i ∈ I ↔ Reach (edge A B) (fun j => V e j ≠ 0) i := by
    simp [I]
  let S : Finset (R ⊕ N) := Finset.univ.filter
    (Sum.elim (fun i : R => i ∉ I)
      (fun d : N => ∀ i ∈ I, A i d = 0))
  have hSleft (i : R) : Sum.inl i ∈ S ↔ i ∉ I := by simp [S]
  have hSright (d : N) : Sum.inr d ∈ S ↔ ∀ i ∈ I, A i d = 0 := by simp [S]
  refine ⟨I,S,hSleft,?_,?_,?_,?_⟩
  · intro d hd i hi
    cases d with
    | inl j =>
      rw [fullA_basis]
      have hne : i ≠ j := by
        intro h
        exact (hSleft j).mp hd (h ▸ hi)
      simp [hne]
    | inr d =>
      exact (hSright d).mp hd i hi
  · intro d hd j hj
    cases d with
    | inl i =>
      rw [fullB_basis]
      have hi : i ∈ I := by
        by_contra hn
        exact hd ((hSleft i).mpr hn)
      have hne : i ≠ j := by
        intro h
        exact hj (h ▸ hi)
      simp [hne]
    | inr d =>
      rw [fullB_other]
      by_contra hb
      apply hd
      apply (hSright d).mpr
      intro i hi
      by_contra ha
      exact hj ((hI j).mpr (reach_step ((hI i).mp hi) ⟨d,ha,hb⟩))
  · intro i hi
    exact reached_zero_of_forbidden A B U V e hNo i ((hI i).mp hi)
  · intro i hi
    by_contra hv
    exact hi ((hI i).mpr (reach_of_src hv))

/-- Bilateral external factors force both coordinate sides nonempty. -/
theorem normalized_bilateral_separation (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K) (e : E)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      UsesExternal e f → ¬ CommonBasis A B U V f)
    (ha : ∃ i, U i e ≠ 0) (hb : ∃ j, V e j ≠ 0) :
    ∃ I : Finset R, ∃ S : Finset (R ⊕ N),
      I.Nonempty ∧ (Finset.univ \ I).Nonempty ∧
      (∀ i : R, Sum.inl i ∈ S ↔ i ∉ I) ∧
      (∀ d ∈ S, ∀ i ∈ I, fullA A U i (Sum.inl d) = 0) ∧
      (∀ d ∉ S, ∀ i ∉ I, fullB B V (Sum.inl d) i = 0) ∧
      (∀ i ∈ I, U i e = 0) ∧
      (∀ i ∉ I, V e i = 0) := by
  classical
  obtain ⟨I,S,hI,hA,hB,hU,hV⟩ := normalized_separation A B U V e hNo
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hjI : j ∈ I := by
    by_contra hn
    exact hj (hV j hn)
  have hiI : i ∉ I := by
    intro hm
    exact hi (hU i hm)
  exact ⟨I,S,⟨j,hjI⟩,⟨i,by simp [hiI]⟩,hI,hA,hB,hU,hV⟩

#print axioms reached_zero_of_forbidden
#print axioms normalized_separation
#print axioms normalized_bilateral_separation

end SafeSerialFour
