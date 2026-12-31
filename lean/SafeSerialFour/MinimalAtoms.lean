import SafeSerialFour.BasisPrefix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable section

/-- Actual rank-one donor atom in the rectangular factorization. -/
def donorAtom (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => A i g * B g j

theorem sum_donorAtoms (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) :
    ∑ g : J, donorAtom A B g = A * B := by
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  rfl

/-- Nonzero weight support, on the actual donor ground. -/
def weightSupport (w : J → K) : Finset J := by
  classical
  exact Finset.univ.filter (fun g => w g ≠ 0)

@[simp] theorem mem_weightSupport (w : J → K) (g : J) :
    g ∈ weightSupport w ↔ w g ≠ 0 := by
  classical
  simp [weightSupport]

def weightedA (A : Matrix (Fin 4) J K) (w : J → K) :
    Matrix (Fin 4) ↥(weightSupport w) K := A.submatrix id Subtype.val

def weightedB (B : Matrix J (Fin 4) K) (w : J → K) :
    Matrix ↥(weightSupport w) (Fin 4) K :=
  fun g i => w g.val * B g.val i

/-- Literal reweighted and restricted matrices have the desired weighted
aggregate. Vanishing labels contribute zero and are dropped entirely. -/
theorem weighted_product (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (w : J → K) : weightedA A w * weightedB B w = ∑ g : J, w g • donorAtom A B g := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  have he : (∑ g : ↥(weightSupport w), A i g.val * (w g.val * B g.val j)) =
      ∑ g ∈ weightSupport w, A i g * (w g * B g j) :=
    Finset.sum_coe_sort _ (fun g => A i g * (w g * B g j))
  change (∑ g : ↥(weightSupport w), A i g.val * (w g.val * B g.val j)) =
      ∑ g : J, w g * (A i g * B g j)
  rw [he]
  calc
    _ = ∑ g : J, A i g * (w g * B g j) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro g _ hg
      have hg0 : w g = 0 := by simpa using hg
      simp [hg0]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      ring

/-- Any literal serial chain in the reduced weighted frame lifts to a
literal chain in the original frame. At every prefix the new row minor
is just the original row minor multiplied by a diagonal weight matrix. -/
theorem weighted_serial_lifts (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (w : J → K) (h : Serial4 (weightedA A w) (weightedB B w)) :
    Serial4 A B := by
  classical
  obtain ⟨r,d,hd⟩ := h
  let d' : Fin 4 ↪ J := d.trans (Function.Embedding.subtype _)
  refine ⟨r,d',fun k hk => ?_⟩
  obtain ⟨ha,hb⟩ := hd k hk
  refine ⟨ha,?_⟩
  have he : (weightedB B w).submatrix (initialSegment d k hk)
      (initialSegment r.toEmbedding k hk) =
      Matrix.diagonal (fun i : Fin k => w (initialSegment d' k hk i)) *
        B.submatrix (initialSegment d' k hk) (initialSegment r.toEmbedding k hk) := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  rw [he,Matrix.det_mul] at hb
  intro hz
  exact hb (by rw [hz,mul_zero])

/-- The exact minimum-size counterexample predicate: failure in this
frame and no failure over the same field on any smaller finite donor
ground. No global serial theorem is built into this definition. -/
def MinimumFailure (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  A * B = 1 ∧ ¬ Serial4 A B ∧
    ∀ (L : Type) [Fintype L] [DecidableEq L],
      Fintype.card L < Fintype.card J →
      ∀ (C : Matrix (Fin 4) L K) (D : Matrix L (Fin 4) K),
        C * D = 1 → Serial4 C D

/-- A minimum failure cannot admit any identity-preserving reweighting with
a zero coefficient, because it would reduce the donor count and the
smaller serial solution would lift. -/
theorem minimum_weights_nonzero (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (w : J → K)
    (hSum : ∑ g : J, w g • donorAtom A B g = 1) : ∀ g, w g ≠ 0 := by
  classical
  intro g hg
  let S := weightSupport w
  have hnot : g ∉ S := by simpa [S,mem_weightSupport,hg]
  have hlt : S ⊂ (Finset.univ : Finset J) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
    intro he
    exact hnot (he.symm ▸ Finset.mem_univ _)
  have hcard : Fintype.card ↥S < Fintype.card J := by
    rw [Fintype.card_coe,← (Finset.card_univ : (Finset.univ : Finset J).card = Fintype.card J)]
    exact Finset.card_lt_card hlt
  have hprod : weightedA A w * weightedB B w = 1 := (weighted_product A B w).trans hSum
  exact hMin.2.1 (weighted_serial_lifts A B w
    (hMin.2.2 ↥S hcard (weightedA A w) (weightedB B w) hprod))

/-- All actual donor atoms of a minimum failure are nonzero. -/
theorem minimum_atom_nonzero (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) : donorAtom A B g ≠ 0 := by
  classical
  intro hg
  let w : J → K := fun j => if j = g then 0 else 1
  have hs : ∑ j : J, w j • donorAtom A B j = 1 := by
    calc
      _ = ∑ j : J, donorAtom A B j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = g
        · subst j
          simp [w,hg]
        · simp [w,he]
      _ = 1 := (sum_donorAtoms A B).trans hMin.1
  exact minimum_weights_nonzero A B hMin w hs g (by simp [w])

/-- Consequently every donor is bilateral in a minimum failure. -/
theorem minimum_bilateral (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) :
    (∀ g, ∃ i, A i g ≠ 0) ∧ (∀ g, ∃ j, B g j ≠ 0) := by
  constructor
  · intro g
    by_contra hn
    push_neg at hn
    apply minimum_atom_nonzero A B hMin g
    ext i j
    change A i g * B g j = 0
    simp [hn i]
  · intro g
    by_contra hn
    push_neg at hn
    apply minimum_atom_nonzero A B hMin g
    ext i j
    change A i g * B g j = 0
    simp [hn j]

/-- The minimum-failure atoms are linearly independent. If a nontrivial
relation existed, normalize its coefficient at one donor to one and
subtract it from the all-one weighting. -/
theorem minimum_atoms_independent (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : LinearIndependent K (donorAtom A B) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc g
  by_contra hn
  let w : J → K := fun j => 1 - (c g)⁻¹ * c j
  have hs : ∑ j : J, w j • donorAtom A B j = 1 := by
    calc
      _ = ∑ j : J, (donorAtom A B j - (c g)⁻¹ • (c j • donorAtom A B j)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [w,sub_smul,mul_smul]
      _ = (∑ j : J, donorAtom A B j) -
          (c g)⁻¹ • (∑ j : J, c j • donorAtom A B j) := by
        rw [Finset.sum_sub_distrib,Finset.smul_sum]
      _ = 1 := by rw [sum_donorAtoms,hMin.1,hc,smul_zero,sub_zero]
  exact minimum_weights_nonzero A B hMin w hs g (by simp [w,hn])

/-- The simple dimension bound; this is already finite and independent of
the later diagonal-rigidity refinement in the ordinary argument. -/
theorem minimum_card_le_sixteen (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : Fintype.card J ≤ 16 := by
  have h := (minimum_atoms_independent A B hMin).fintype_card_le_finrank
  rw [Module.finrank_matrix] at h
  simpa using h

#print axioms sum_donorAtoms
#print axioms weighted_product
#print axioms weighted_serial_lifts
#print axioms minimum_weights_nonzero
#print axioms minimum_atom_nonzero
#print axioms minimum_bilateral
#print axioms minimum_atoms_independent
#print axioms minimum_card_le_sixteen

end
end SafeSerialFour
