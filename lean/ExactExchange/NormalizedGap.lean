import ExactExchange.SignatureRank
import ExactExchange.Augment

/-! A genuine no-one-external theorem for the normalized donor arrays.
Reachability is the actual alternating replacement graph; the
signature rank lemma counts its resulting blocks. -/

namespace MatroidGap
noncomputable section

variable {K R N E : Type} [Field K]
    [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]
    [Fintype E] [DecidableEq E]

/-- Normalized good columns comprise the reference identity basis
and the nonbasis block A,B. If no genuine common basis has one
external atom, the nonbasis donor count is at least the basis count. -/
theorem normalized_gap (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K)
    (hRel : (1 : Matrix R R K) + A * B = U * V)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      OneExternal f → ¬ CommonBasis A B U V f) :
    Fintype.card R ≤ Fintype.card N := by
  classical
  let sigR : R → Finset E := fun i =>
    Finset.univ.filter (fun e => Reach (edge A B) (fun j => V e j ≠ 0) i)
  let sigN : N → Finset E := fun g =>
    Finset.univ.filter (fun e =>
      ∃ i : R, Reach (edge A B) (fun j => V e j ≠ 0) i ∧ A i g ≠ 0)
  have hr_mem (i : R) (e : E) :
      e ∈ sigR i ↔ Reach (edge A B) (fun j => V e j ≠ 0) i := by
    simp [sigR]
  have hn_mem (g : N) (e : E) :
      e ∈ sigN g ↔ ∃ i : R,
        Reach (edge A B) (fun j => V e j ≠ 0) i ∧ A i g ≠ 0 := by
    simp [sigN]
  have hA : ∀ i g, A i g ≠ 0 → sigR i ⊆ sigN g := by
    intro i g ha e he
    exact (hn_mem g e).mpr ⟨i, (hr_mem i e).mp he, ha⟩
  have hB : ∀ g j, B g j ≠ 0 → sigN g ⊆ sigR j := by
    intro g j hb e he
    obtain ⟨i, hi, ha⟩ := (hn_mem g e).mp he
    have hed : edge A B i j := ⟨g, ha, hb⟩
    exact (hr_mem j e).mpr (reach_step hi hed)
  have hZero : ∀ i j, sigR i = sigR j →
      ((1 : Matrix R R K) + A * B) i j = 0 := by
    intro i j heq
    rw [hRel, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro e _
    by_cases hv : V e j = 0
    · simp [hv]
    have hrj : Reach (edge A B) (fun k => V e k ≠ 0) j :=
      reach_of_src hv
    have hj : e ∈ sigR j := (hr_mem j e).mpr hrj
    have hi : e ∈ sigR i := by rw [heq]; exact hj
    have hui : U i e = 0 :=
      reachable_no_target A B U V hNo e i ((hr_mem i e).mp hi)
    simp [hui]
  exact signature_card_le A B sigR sigN hA hB hZero

/-- Strictly fewer nonbasis good donors guarantee a genuine common
basis containing exactly one external atom. -/
theorem normalized_oneExternal (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K)
    (hRel : (1 : Matrix R R K) + A * B = U * V)
    (hcard : Fintype.card N < Fintype.card R) :
    ∃ f : R ↪ ((R ⊕ N) ⊕ E),
      OneExternal f ∧ CommonBasis A B U V f := by
  classical
  by_contra h
  have hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      OneExternal f → ¬ CommonBasis A B U V f := by
    intro f he hf
    exact h ⟨f, he, hf⟩
  exact (not_le_of_gt hcard) (normalized_gap A B U V hRel hNo)

end
end MatroidGap

#print axioms MatroidGap.normalized_gap
#print axioms MatroidGap.normalized_oneExternal
