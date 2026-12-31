import SafeSerialFour.SafeCharFour
import SafeSerialFour.TightGram
import ExactExchange.Reach

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R S T J : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype S] [Fintype T] [Fintype J] [DecidableEq J]

/-- Any two-block decomposition of the identity gives the projection
rank-cut lower bound, irrespective of independence or characteristic. -/
theorem rank_cut_lower (A₁ : Matrix R S K) (B₁ : Matrix S R K)
    (A₂ : Matrix R T K) (B₂ : Matrix T R K)
    (hSum : A₁ * B₁ + A₂ * B₂ = 1) :
    Fintype.card R ≤ A₁.rank + B₂.rank := by
  have hle : LinearMap.ker B₂.mulVecLin ≤ LinearMap.range A₁.mulVecLin := by
    intro x hx
    have hx0 : B₂.mulVecLin x = 0 := LinearMap.mem_ker.mp hx
    refine ⟨B₁.mulVecLin x,?_⟩
    have he := congrArg (fun M : Matrix R R K => M.mulVecLin x) hSum
    rw [Matrix.mulVecLin_add,Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,
      Matrix.mulVecLin_one] at he
    change A₁.mulVecLin (B₁.mulVecLin x) + A₂.mulVecLin (B₂.mulVecLin x) = x at he
    simpa [hx0] using he
  have hd := Submodule.finrank_mono hle
  change Module.finrank K (LinearMap.ker B₂.mulVecLin) ≤ A₁.rank at hd
  have hh := B₂.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hh
  change B₂.rank + Module.finrank K (LinearMap.ker B₂.mulVecLin) = Fintype.card R at hh
  omega

/-- Any directed Gram cut with no arcs from the row side to the column
side would be rank-tight. Under all bilateral atoms and the global trace
pair condition, every proper cut has such an arc. -/
theorem gram_cut_nonzero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (ha : ∀ g, ∃ i, A i g ≠ 0) (hb : ∀ g, ∃ i, B g i ≠ 0)
    (S : Finset J) (hS : S.Nonempty) (hT : (Finset.univ \ S).Nonempty) :
    ∃ g ∈ Finset.univ \ S, ∃ h ∈ S, (B*A) g h ≠ 0 := by
  classical
  by_contra hn
  let T := Finset.univ \ S
  let A₁ := columnBlock A S
  let B₁ := rowBlock B S
  let A₂ := columnBlock A T
  let B₂ := rowBlock B T
  have hSum : A₁ * B₁ + A₂ * B₂ = 1 := (partial_product_split A B S).trans hAB
  have hZero : B₂ * A₁ = 0 := by
    ext g h
    change (B*A) g.val h.val = 0
    by_contra hne
    exact hn ⟨g.val,g.property,h.val,h.property,hne⟩
  have hlow := rank_cut_lower A₁ B₁ A₂ B₂ hSum
  have hhigh := Matrix.rank_add_rank_le_card_of_mul_eq_zero hZero
  have hr : A₁.rank + B₂.rank = 4 := by
    rw [Fintype.card_fin] at hlow hhigh
    omega
  rcases gram_tight_cut_trivial A B hAB hPair S hr with h | h
  · obtain ⟨g,hg⟩ := hS
    obtain ⟨i,hi⟩ := ha g
    exact hi (congrArg (fun M : Matrix (Fin 4) ↥S K => M i ⟨g,hg⟩) h)
  · obtain ⟨g,hg⟩ := hT
    obtain ⟨i,hi⟩ := hb g
    exact hi (congrArg (fun M : Matrix ↥T (Fin 4) K => M ⟨g,hg⟩ i) h)

/-- All labels of the full directed Gram graph are mutually reachable.
Reach is the earlier actual finite-path relation, not an abstract
connectivity assumption. -/
theorem gram_strongly_connected [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (ha : ∀ g, ∃ i, A i g ≠ 0) (hb : ∀ g, ∃ i, B g i ≠ 0)
    (g h : J) : Reach (fun i j => (B*A) i j ≠ 0) (fun i => i = g) h := by
  classical
  by_contra hn
  let T := Finset.univ.filter (fun j => Reach (fun i j => (B*A) i j ≠ 0)
    (fun i => i = g) j)
  let S := Finset.univ \ T
  have hm (j : J) : j ∈ T ↔ Reach (fun i j => (B*A) i j ≠ 0)
      (fun i => i = g) j := by simp [T]
  have hS : S.Nonempty := ⟨h,by simp [S,hm,hn]⟩
  have hg : g ∈ T := (hm g).mpr (reach_of_src rfl)
  have hT : (Finset.univ \ S).Nonempty := ⟨g,by simp [S,hg]⟩
  obtain ⟨i,hi,j,hj,hed⟩ := gram_cut_nonzero A B hAB hPair ha hb S hS hT
  have hiT : i ∈ T := by simpa [S] using hi
  have hjT : j ∉ T := by simpa [S] using hj
  exact hjT ((hm j).mpr (reach_step ((hm i).mp hiT) hed))

#print axioms rank_cut_lower
#print axioms gram_cut_nonzero
#print axioms gram_strongly_connected

end SafeSerialFour
