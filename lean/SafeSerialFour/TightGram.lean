import SafeSerialFour.SafeCharFour
import SafeSerialFour.TightProjection

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K R J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

noncomputable section

def columnBlock (A : Matrix R J K) (S : Finset J) : Matrix R ↥S K :=
  A.submatrix id Subtype.val

def rowBlock (B : Matrix J R K) (S : Finset J) : Matrix ↥S R K :=
  B.submatrix Subtype.val id

theorem partial_product_split (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J) :
    columnBlock A S * rowBlock B S +
      columnBlock A (Finset.univ \ S) * rowBlock B (Finset.univ \ S) = A * B := by
  ext i j
  change (∑ x : ↥S, A i x.val * B x.val j) +
      (∑ x : ↥(Finset.univ \ S), A i x.val * B x.val j) =
      ∑ x : J, A i x * B x j
  rw [Finset.sum_coe_sort S (fun x => A i x * B x j),
    Finset.sum_coe_sort (Finset.univ \ S) (fun x => A i x * B x j)]
  simpa only [add_comm] using
    (Finset.sum_sdiff (Finset.subset_univ S) :
      (∑ x ∈ Finset.univ \ S, A i x * B x j) +
      (∑ x ∈ S, A i x * B x j) = ∑ x ∈ Finset.univ, A i x * B x j)

theorem partial_trace (A : Matrix R J K) (B : Matrix J R K)
    (S : Finset J) :
    (columnBlock A S * rowBlock B S).trace =
      ∑ j ∈ S, (B * A) j j := by
  rw [Matrix.trace_mul_comm]
  change (∑ j : ↥S, (B * A) j.val j.val) = _
  exact Finset.sum_coe_sort S (fun j => (B * A) j j)

/-- Every entry of a rank-zero rectangular matrix is zero. -/
theorem matrix_eq_zero_of_rank_zero {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y K) (h : M.rank = 0) : M = 0 := by
  ext i j
  change M i j = 0
  by_contra hn
  let C : Matrix (Fin 1) (Fin 1) K := M.submatrix (fun _ => i) (fun _ => j)
  have hd : C.det ≠ 0 := by rwa [Matrix.det_fin_one]
  have hr : C.rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hd]
    simp
  have hle := Matrix.rank_submatrix_le M (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  change C.rank ≤ M.rank at hle
  omega

/-- Global tight-cut rigidity under the exact rank-four active-pair Gram
condition. The hypotheses are matrix literals, not an unspecified
matroid-intersection oracle. Every rank-tight partition has a rank-zero
side, and in fact its entire corresponding factor vanishes. -/
theorem gram_tight_cut_trivial [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h : J, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (S : Finset J)
    (hRank : (columnBlock A S).rank + (rowBlock B (Finset.univ \ S)).rank = 4) :
    columnBlock A S = 0 ∨ rowBlock B (Finset.univ \ S) = 0 := by
  classical
  let T := Finset.univ \ S
  let A₁ := columnBlock A S
  let B₁ := rowBlock B S
  let A₂ := columnBlock A T
  let B₂ := rowBlock B T
  have hSum : A₁ * B₁ + A₂ * B₂ = 1 := (partial_product_split A B S).trans hAB
  have hRank' : A₁.rank + B₂.rank = Fintype.card (Fin 4) := by simpa using hRank
  have hz := tight_cross_zero A₁ B₁ A₂ B₂ hSum hRank'
  have hCut (g : J) (hg : g ∈ S) (h : J) (hh : h ∈ T) :
      (B*A) h g = 0 := by
    have he := congrArg (fun M : Matrix ↥T ↥S K => M ⟨h,hh⟩ ⟨g,hg⟩) hz
    exact he
  have ht : (A₁ * B₁).trace = 0 ∨
      (A₁ * B₁).trace = (Fintype.card (Fin 4) : K) := by
    by_cases hex : ∃ g ∈ S, (B*A) g g ≠ 0
    · obtain ⟨g,hg,hgn⟩ := hex
      have hT : ∀ h ∈ T, (B*A) h h = 0 := by
        intro h hh
        by_contra hn
        have he := hPair g h hgn hn
        rw [pairTerm,hCut g hg h hh,mul_zero,sub_zero] at he
        exact mul_ne_zero hgn hn he
      have hZ : (A₂ * B₂).trace = 0 := by
        rw [show (A₂ * B₂).trace = (∑ j ∈ T, (B*A) j j) from partial_trace A B T]
        exact Finset.sum_eq_zero hT
      right
      have he := congrArg Matrix.trace hSum
      rw [Matrix.trace_add,hZ,add_zero,Matrix.trace_one] at he
      exact he
    · left
      rw [show (A₁ * B₁).trace = (∑ j ∈ S, (B*A) j j) from partial_trace A B S]
      apply Finset.sum_eq_zero
      intro g hg
      by_contra hn
      exact hex ⟨g,hg,hn⟩
  rcases tight_zero_rank_side A₁ B₁ A₂ B₂ hSum hRank' (by simp) ht with ha | hb
  · exact Or.inl (matrix_eq_zero_of_rank_zero A₁ ha)
  · exact Or.inr (matrix_eq_zero_of_rank_zero B₂ hb)

#print axioms partial_product_split
#print axioms partial_trace
#print axioms matrix_eq_zero_of_rank_zero
#print axioms gram_tight_cut_trivial

end
end SafeSerialFour
