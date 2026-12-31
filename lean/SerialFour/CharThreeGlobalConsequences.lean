import SerialFour.CharThreeGlobalCut
import SerialFour.GramConnected
import SerialFour.ActualNearTight

open scoped BigOperators Matrix

namespace SerialFour
open MatroidGap
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
noncomputable section

/-- Any directed Gram cut with no arcs from the row side to the column
side would be rank-tight. Under all bilateral atoms and the global trace
pair condition, every proper cut has such an arc. -/
theorem gram_cut_nonzero_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (hPartner : ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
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
  rcases gram_tight_cut_trivial_charThree A B hAB hPair hPartner S hr with h | h
  · obtain ⟨g,hg⟩ := hS
    obtain ⟨i,hi⟩ := ha g
    exact hi (congrArg (fun M : Matrix (Fin 4) ↥S K => M i ⟨g,hg⟩) h)
  · obtain ⟨g,hg⟩ := hT
    obtain ⟨i,hi⟩ := hb g
    exact hi (congrArg (fun M : Matrix ↥T (Fin 4) K => M ⟨g,hg⟩ i) h)

/-- All labels of the full directed Gram graph are mutually reachable.
Reach is the earlier actual finite-path relation, not an abstract
connectivity assumption. -/
theorem gram_strongly_connected_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 →
      pairTerm (B*A) g h = 0)
    (hPartner : ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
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
  obtain ⟨i,hi,j,hj,hed⟩ := gram_cut_nonzero_charThree A B hAB hPair hPartner ha hb S hS hT
  have hiT : i ∈ T := by simpa [S] using hi
  have hjT : j ∉ T := by simpa [S] using hj
  exact hjT ((hm j).mpr (reach_step ((hm i).mp hiT) hed))


/-- Actual near-tight rank witness for an absent independent donor pair
in the original rectangular identity frame. The first donor is bilateral;
the second is nonproportional to it in BOTH factors. Under the traced
pair condition, the first donor is usable by the previously verified
global theorem. Absence of a full endpoint through the pair then gives
original donor sets whose intersection is exactly the pair, which
cover all labels and whose two literal factor ranks sum to five.
This is the represented rank-four cut used in the final plane arguments. -/
theorem gram_absent_pair_near_tight_charThree [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A * B = 1)
    (hPair : ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0)
    (hPartner : ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0)
    (g h : J)
    (ha : ∃ i, A i g ≠ 0) (hb : ∃ j, B g j ≠ 0)
    (hna : ¬ ∃ c : K, ∀ i, A i h = c * A i g)
    (hnb : ¬ ∃ c : K, ∀ i, B h i = c * B g i)
    (hNo : ∀ f : Fin 4 ↪ J, g ∈ Set.range f → h ∈ Set.range f →
      ¬ ((A.submatrix id f).det ≠ 0 ∧ (B.submatrix f id).det ≠ 0)) :
    ∃ S T : Finset J,
      S ∪ T = Finset.univ ∧ S ∩ T = {g,h} ∧
      2 ≤ (columnBlock A S).rank ∧ 2 ≤ (rowBlock B T).rank ∧
      (columnBlock A S).rank + (rowBlock B T).rank = 5 := by
  classical
  obtain ⟨f,hA,hB,r,hr⟩ := gram_bilateral_usable_charThree A B hAB hPair hPartner g ha hb
  have hh : h ∉ Set.range f := by
    intro hm
    exact hNo f ⟨r,hr⟩ hm ⟨hA,hB⟩
  let s := pairRowEquiv r
  let f' := s.toEmbedding.trans f
  have hh' : h ∉ Set.range f' := by
    rintro ⟨x,hx⟩
    exact hh ⟨s x,hx⟩
  let q := pairDonorEquiv f' h hh'
  have hqfirst : q pairFirst = g := by
    change f (s (Sum.inl ())) = g
    rw [show s (Sum.inl ()) = r from pairRowEquiv_first r]
    exact hr
  have hqsecond : q pairSecond = h := rfl
  let A' := A.submatrix s q
  let B' := B.submatrix q s
  have hA' : (A'.submatrix id (pairRef (N := OtherLabels f' h))).det ≠ 0 := by
    have he : A'.submatrix id (pairRef (N := OtherLabels f' h)) =
        (A.submatrix id f).submatrix s s := by
      ext i j
      change A (s i) (q (pairRef j)) = A (s i) (f (s j))
      rw [show q (pairRef j) = f' j from pairDonorEquiv_ref f' h hh' j]
      rfl
    rw [he,Matrix.det_submatrix_equiv_self]
    exact hA
  have hB' : (B'.submatrix (pairRef (N := OtherLabels f' h)) id).det ≠ 0 := by
    have he : B'.submatrix (pairRef (N := OtherLabels f' h)) id =
        (B.submatrix f id).submatrix s s := by
      ext i j
      change B (q (pairRef i)) (s j) = B (f (s i)) (s j)
      rw [show q (pairRef i) = f' i from pairDonorEquiv_ref f' h hh' i]
      rfl
    rw [he,Matrix.det_submatrix_equiv_self]
    exact hB
  have hna' : ¬ ∃ c : K, ∀ i, A' i pairSecond = c * A' i pairFirst := by
    rintro ⟨c,hc⟩
    apply hna
    refine ⟨c,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := s.surjective i
    have he := hc j
    change A (s j) (q pairSecond) = c * A (s j) (q pairFirst) at he
    simpa only [hqfirst,hqsecond] using he
  have hnb' : ¬ ∃ c : K, ∀ i, B' pairSecond i = c * B' pairFirst i := by
    rintro ⟨c,hc⟩
    apply hnb
    refine ⟨c,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := s.surjective i
    have he := hc j
    change B (q pairSecond) (s j) = c * B (q pairFirst) (s j) at he
    simpa only [hqfirst,hqsecond] using he
  have hNo' : ∀ k : (Unit ⊕ Fin 3) ↪ PairLabels (Fin 3) (OtherLabels f' h),
      pairFirst ∈ Set.range k → pairSecond ∈ Set.range k →
      ¬ ((A'.submatrix id k).det ≠ 0 ∧ (B'.submatrix k id).det ≠ 0) := by
    intro k hk₁ hk₂ hk
    let k' := s.symm.toEmbedding.trans (k.trans q.toEmbedding)
    have hgk : g ∈ Set.range k' := by
      obtain ⟨i,hi⟩ := hk₁
      refine ⟨s i,?_⟩
      change q (k (s.symm (s i))) = g
      rw [Equiv.symm_apply_apply,hi,hqfirst]
    have hhk : h ∈ Set.range k' := by
      obtain ⟨i,hi⟩ := hk₂
      refine ⟨s i,?_⟩
      change q (k (s.symm (s i))) = h
      rw [Equiv.symm_apply_apply,hi,hqsecond]
    apply hNo k' hgk hhk
    have heA : A.submatrix id k' = (A'.submatrix id k).submatrix s.symm s.symm := by
      ext i j
      change A i (q (k (s.symm j))) = A (s (s.symm i)) (q (k (s.symm j)))
      rw [Equiv.apply_symm_apply]
    have heB : B.submatrix k' id = (B'.submatrix k id).submatrix s.symm s.symm := by
      ext i j
      change B (q (k (s.symm i))) j = B (q (k (s.symm i))) (s (s.symm j))
      rw [Equiv.apply_symm_apply]
    rw [heA,heB,Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self]
    exact hk
  obtain ⟨S,T,hunion,hinter,hx,hy,hR⟩ :=
    raw_absent_pair_near_tight A' B' hA' hB' hna' hnb' hNo'
  have hcol : (columnBlock A' S).rank =
      (columnBlock A (S.map q.toEmbedding)).rank := by
    have he : columnBlock A' S =
        (columnBlock A (S.map q.toEmbedding)).submatrix s
          (Finset.equivMap q.toEmbedding S) := by
      ext i j
      rfl
    rw [he,Matrix.rank_submatrix]
  have hrow : (rowBlock B' T).rank =
      (rowBlock B (T.map q.toEmbedding)).rank := by
    have he : rowBlock B' T =
        (rowBlock B (T.map q.toEmbedding)).submatrix
          (Finset.equivMap q.toEmbedding T) s := by
      ext i j
      rfl
    rw [he,Matrix.rank_submatrix]
  rw [hcol] at hx hR
  rw [hrow] at hy hR
  refine ⟨S.map q.toEmbedding,T.map q.toEmbedding,?_,?_,hx,hy,?_⟩
  · rw [← Finset.map_union,hunion,Finset.map_univ_equiv]
  · rw [← Finset.map_inter,hinter,Finset.map_insert,Finset.map_singleton]
    rw [show q.toEmbedding pairFirst = g from hqfirst,
      show q.toEmbedding pairSecond = h from hqsecond]
  · simpa using hR


end
end SerialFour
#print axioms SerialFour.gram_strongly_connected_charThree
#print axioms SerialFour.gram_absent_pair_near_tight_charThree
