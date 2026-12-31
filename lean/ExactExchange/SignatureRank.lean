import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Signature blocks of normalized donor arrays. The separation
certificate is consumed here; its actual existence is proved separately. -/

namespace MatroidGap
noncomputable section
open Matrix

variable {K R N E : Type} [Field K]
    [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N] [DecidableEq E]

def sigFiber {α : Type*} [Fintype α] (f : α → Finset E) (t : Finset E) :
    Finset α := Finset.univ.filter (fun i => f i = t)

@[simp] theorem mem_sigFiber {α : Type*} [Fintype α] (f : α → Finset E)
    (t : Finset E) (i : α) : i ∈ sigFiber f t ↔ f i = t := by
  simp [sigFiber]

/-- On one signature block, the nonbasis donor factors multiply to
minus the identity. Negating the second factor gives an ordinary
right inverse, so rank bounds apply even in characteristic two. -/
theorem signature_block_card_le (A : Matrix R N K) (B : Matrix N R K)
    (sigR : R → Finset E) (sigN : N → Finset E)
    (hA : ∀ i g, A i g ≠ 0 → sigR i ⊆ sigN g)
    (hB : ∀ g j, B g j ≠ 0 → sigN g ⊆ sigR j)
    (hzero : ∀ i j, sigR i = sigR j →
      ((1 : Matrix R R K) + A * B) i j = 0)
    (t : Finset E) :
    (sigFiber sigR t).card ≤ (sigFiber sigN t).card := by
  classical
  let M : Matrix (sigFiber sigR t) (sigFiber sigN t) K :=
    A.submatrix Subtype.val Subtype.val
  let L : Matrix (sigFiber sigN t) (sigFiber sigR t) K :=
    B.submatrix Subtype.val Subtype.val
  have hprod : M * (-L) = 1 := by
    rw [Matrix.mul_neg]
    ext i j
    have hi : sigR i.val = t := (mem_sigFiber _ _ _).mp i.property
    have hj : sigR j.val = t := (mem_sigFiber _ _ _).mp j.property
    have hout : ∀ g : N, g ∉ sigFiber sigN t →
        A i.val g * B g j.val = 0 := by
      intro g hg
      by_cases ha : A i.val g = 0
      · simp [ha]
      by_cases hb : B g j.val = 0
      · simp [hb]
      have h1 : sigN g ⊆ t := by simpa only [hj] using hB g j.val hb
      have h2 : t ⊆ sigN g := by simpa only [hi] using hA i.val g ha
      have heq : sigN g = t := Finset.Subset.antisymm h1 h2
      exact False.elim (hg ((mem_sigFiber _ _ _).mpr heq))
    have hs : (∑ g ∈ sigFiber sigN t, A i.val g * B g j.val) =
        ∑ g : N, A i.val g * B g j.val := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      exact hout g hg
    have hz : (if i.val = j.val then (1 : K) else 0) +
        (∑ g : N, A i.val g * B g j.val) = 0 := by
      simpa only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply] using
        hzero i.val j.val (hi.trans hj.symm)
    change -(∑ g : ↥(sigFiber sigN t), A i.val g.val * B g.val j.val) =
      (1 : Matrix (sigFiber sigR t) (sigFiber sigR t) K) i j
    have hco : (∑ g : ↥(sigFiber sigN t), A i.val g.val * B g.val j.val) =
        ∑ g ∈ sigFiber sigN t, A i.val g * B g j.val :=
      Finset.sum_coe_sort (sigFiber sigN t) (fun g : N => A i.val g * B g j.val)
    rw [hco, hs, Matrix.one_apply]
    have hneg : -(∑ g : N, A i.val g * B g j.val) =
        (if i.val = j.val then (1 : K) else 0) :=
      add_right_cancel (show -(∑ g : N, A i.val g * B g j.val) +
        (∑ g : N, A i.val g * B g j.val) =
        (if i.val = j.val then (1 : K) else 0) +
        (∑ g : N, A i.val g * B g j.val) by rw [neg_add_cancel, hz])
    by_cases hij : i = j
    · subst j
      simpa using hneg
    · have hv : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simpa [hv, hij] using hneg
  have hh := (Matrix.rank_mul_le_left M (-L)).trans (Matrix.rank_le_card_width M)
  rw [hprod, Matrix.rank_one, Fintype.card_coe, Fintype.card_coe] at hh
  exact hh

/-- The total nonbasis donor count is at least the normalized
common-basis count whenever the reachability signature blocks separate
all one-external exchanges and the signed matrix relation holds. -/
theorem signature_card_le (A : Matrix R N K) (B : Matrix N R K)
    (sigR : R → Finset E) (sigN : N → Finset E)
    (hA : ∀ i g, A i g ≠ 0 → sigR i ⊆ sigN g)
    (hB : ∀ g j, B g j ≠ 0 → sigN g ⊆ sigR j)
    (hzero : ∀ i j, sigR i = sigR j →
      ((1 : Matrix R R K) + A * B) i j = 0) :
    Fintype.card R ≤ Fintype.card N := by
  classical
  let tags : Finset (Finset E) :=
    (Finset.univ : Finset R).image sigR ∪ (Finset.univ : Finset N).image sigN
  have htagR (i : R) : sigR i ∈ tags := by
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩))
  have htagN (g : N) : sigN g ∈ tags := by
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨g, Finset.mem_univ _, rfl⟩))
  have heR : (Finset.univ : Finset R).filter (fun i => sigR i ∈ tags) =
      Finset.univ := by
    ext i
    simp [htagR i]
  have heN : (Finset.univ : Finset N).filter (fun i => sigN i ∈ tags) =
      Finset.univ := by
    ext i
    simp [htagN i]
  have hsumR : ∑ t ∈ tags, (sigFiber sigR t).card = Fintype.card R := by
    unfold sigFiber
    rw [Finset.sum_card_fiberwise_eq_card_filter, heR, Finset.card_univ]
  have hsumN : ∑ t ∈ tags, (sigFiber sigN t).card = Fintype.card N := by
    unfold sigFiber
    rw [Finset.sum_card_fiberwise_eq_card_filter, heN, Finset.card_univ]
  have hh : (∑ t ∈ tags, (sigFiber sigR t).card) ≤
      ∑ t ∈ tags, (sigFiber sigN t).card := by
    exact Finset.sum_le_sum (fun t _ =>
      signature_block_card_le A B sigR sigN hA hB hzero t)
  rwa [hsumR, hsumN] at hh

end
end MatroidGap

#print axioms MatroidGap.signature_block_card_le
#print axioms MatroidGap.signature_card_le
