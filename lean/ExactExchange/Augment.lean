import ExactExchange.Normalized
import ExactExchange.KernelBlock

namespace MatroidGap

variable {R N E K : Type*} [DecidableEq R] [Fintype R] [Field K]
variable {A : Matrix R N K} {B : Matrix N R K}
    {U : Matrix R E K} {V : Matrix E R K} {e : E}

namespace ChosenPath

theorem a_diagonal (p : ChosenPath A B U V e) (i : Fin (p.path.n + 1)) :
    fullA A U (p.path.vertex i) (p.nextDonor i) ≠ 0 := by
  by_cases hi : i.val < p.path.n
  · let k : Fin p.path.n := ⟨i.val, hi⟩
    have hk : k.castSucc = i := Fin.ext rfl
    rw [p.nextDonor_of_lt i hi, fullA_other]
    change A (p.path.vertex i) (p.donor k) ≠ 0
    rw [← hk]
    exact p.a_ne k
  · have hlast : i = Fin.last p.path.n := by
      apply Fin.ext
      change i.val = p.path.n
      omega
    rw [hlast, p.nextDonor_last, fullA_external]
    exact p.path.target

theorem a_above (p : ChosenPath A B U V e) (i j : Fin (p.path.n + 1))
    (h : i.val < j.val) :
    fullA A U (p.path.vertex i) (p.nextDonor j) = 0 := by
  by_cases hj : j.val < p.path.n
  · let k : Fin p.path.n := ⟨j.val, hj⟩
    rw [p.nextDonor_of_lt j hj, fullA_other]
    change A (p.path.vertex i) (p.donor k) = 0
    by_contra hn
    apply p.path.noShortcut i k.succ
    · change i.val + 1 < j.val + 1
      omega
    · exact ⟨p.donor k, hn, p.b_ne k⟩
  · have hlast : j = Fin.last p.path.n := by
      apply Fin.ext
      change j.val = p.path.n
      omega
    rw [hlast, p.nextDonor_last, fullA_external]
    by_contra hn
    apply p.path.noEarlierTarget i
    · omega
    · exact hn

@[simp] theorem prevDonor_zero (p : ChosenPath A B U V e) :
    p.nextDonor (prevPerm p.path.n 0) = Sum.inr e := by
  rw [prevPerm_zero, p.nextDonor_last]

theorem prevDonor_succ (p : ChosenPath A B U V e) (i : Fin p.path.n) :
    p.nextDonor (prevPerm p.path.n i.succ) = Sum.inl (Sum.inr (p.donor i)) := by
  rw [prevPerm_succ]
  exact p.nextDonor_of_lt i.castSucc i.isLt

theorem b_diagonal (p : ChosenPath A B U V e) (i : Fin (p.path.n + 1)) :
    fullB B V (p.nextDonor (prevPerm p.path.n i)) (p.path.vertex i) ≠ 0 := by
  by_cases hi : i.val = 0
  · have h0 : i = 0 := Fin.ext hi
    rw [h0, p.prevDonor_zero, fullB_external]
    exact p.path.source
  · let k : Fin p.path.n := ⟨i.val - 1, by omega⟩
    have hk : k.succ = i := by
      apply Fin.ext
      change (i.val - 1) + 1 = i.val
      omega
    rw [← hk, p.prevDonor_succ, fullB_other]
    exact p.b_ne k

theorem b_above (p : ChosenPath A B U V e) (i j : Fin (p.path.n + 1))
    (h : j.val < i.val) :
    fullB B V (p.nextDonor (prevPerm p.path.n j)) (p.path.vertex i) = 0 := by
  by_cases hj : j.val = 0
  · have h0 : j = 0 := Fin.ext hj
    rw [h0, p.prevDonor_zero, fullB_external]
    by_contra hn
    exact p.path.noLaterSource i (by omega) hn
  · let k : Fin p.path.n := ⟨j.val - 1, by omega⟩
    have hk : k.succ = j := by
      apply Fin.ext
      change (j.val - 1) + 1 = j.val
      omega
    rw [← hk, p.prevDonor_succ, fullB_other]
    by_contra hn
    apply p.path.noShortcut k.castSucc i
    · change (j.val - 1) + 1 < i.val
      omega
    · exact ⟨p.donor k, p.a_ne k, hn⟩

theorem a_det_ne_zero (p : ChosenPath A B U V e) :
    ((fullA A U).submatrix id p.pathBasis).det ≠ 0 := by
  classical
  let r : Fin (p.path.n + 1) ↪ R := ⟨p.path.vertex, p.path.injective⟩
  let M : Matrix R R K := (fullA A U).submatrix id p.pathBasis
  change M.det ≠ 0
  apply det_ne_zero_of_ordered_path r r (fun i => i.val) Fin.val_injective rfl M
  · intro i j hj
    have h : j ∉ Set.range p.path.vertex := hj
    change fullA A U i (p.pathBasis j) = if i = j then 1 else 0
    rw [p.pathBasis_outside ⟨j, h⟩, fullA_basis]
  · intro i
    change fullA A U (p.path.vertex i) (p.pathBasis (p.path.vertex i)) ≠ 0
    rw [p.pathBasis_path]
    exact p.a_diagonal i
  · intro i j hij
    change fullA A U (p.path.vertex i) (p.pathBasis (p.path.vertex j)) = 0
    rw [p.pathBasis_path]
    exact p.a_above i j hij

theorem b_det_ne_zero (p : ChosenPath A B U V e) :
    ((fullB B V).submatrix p.pathBasis id).det ≠ 0 := by
  classical
  let r : Fin (p.path.n + 1) ↪ R := ⟨p.path.vertex, p.path.injective⟩
  let c : Fin (p.path.n + 1) ↪ R := (prevPerm p.path.n).toEmbedding.trans r
  let key : Fin (p.path.n + 1) → ℕ := fun i => p.path.n - i.val
  have hkey : Function.Injective key := by
    intro i j hij
    apply Fin.ext
    change p.path.n - i.val = p.path.n - j.val at hij
    omega
  have hrange : Set.range r = Set.range c := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(prevPerm p.path.n).symm i, ?_⟩
      change r (prevPerm p.path.n ((prevPerm p.path.n).symm i)) = r i
      rw [Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact ⟨prevPerm p.path.n i, rfl⟩
  let M : Matrix R R K := (fullB B V).submatrix p.pathBasis id
  change M.det ≠ 0
  rw [← Matrix.det_transpose M]
  apply det_ne_zero_of_ordered_path r c key hkey hrange M.transpose
  · intro i j hj
    have h : j ∉ Set.range p.path.vertex := by
      change j ∉ Set.range r
      rwa [hrange]
    change fullB B V (p.pathBasis j) i = if i = j then 1 else 0
    rw [p.pathBasis_outside ⟨j, h⟩, fullB_basis]
    simp [eq_comm]
  · intro i
    change fullB B V (p.pathBasis (p.path.vertex (prevPerm p.path.n i)))
      (p.path.vertex i) ≠ 0
    rw [p.pathBasis_path]
    exact p.b_diagonal i
  · intro i j hij
    have hh : j.val < i.val := by
      change p.path.n - i.val < p.path.n - j.val at hij
      omega
    change fullB B V (p.pathBasis (p.path.vertex (prevPerm p.path.n j)))
      (p.path.vertex i) = 0
    rw [p.pathBasis_path]
    exact p.b_above i j hh

theorem pathBasis_common (p : ChosenPath A B U V e) :
    CommonBasis A B U V p.pathBasis := ⟨p.a_det_ne_zero, p.b_det_ne_zero⟩

end ChosenPath

/-- The specialized one-external augmentation obstruction:
no source-to-target path can exist if every one-external basis is forbidden. -/
theorem reachable_no_target (A : Matrix R N K) (B : Matrix N R K)
    (U : Matrix R E K) (V : Matrix E R K)
    (hNo : ∀ f : R ↪ ((R ⊕ N) ⊕ E),
      OneExternal f → ¬ CommonBasis A B U V f)
    (e : E) (i : R)
    (hr : Reach (edge A B) (fun j => V e j ≠ 0) i) : U i e = 0 := by
  by_contra hu
  obtain ⟨p⟩ := chosenPath_exists A B U V e i hr hu
  exact hNo p.pathBasis p.pathBasis_oneExternal p.pathBasis_common

#print axioms ChosenPath.a_det_ne_zero
#print axioms ChosenPath.b_det_ne_zero
#print axioms reachable_no_target

end MatroidGap
