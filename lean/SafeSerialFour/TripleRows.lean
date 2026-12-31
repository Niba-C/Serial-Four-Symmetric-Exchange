import SafeSerialFour.TripleResidual
import SafeSerialFour.TripleEndpoint

open Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 2000000

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- A nonzero three-label Gram determinant supplies one actual paired
three-row selection, in increasing order among the four original rows. -/
theorem tripleTerm_has_paired_rows (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {g h p : J} (ht : tripleTerm (B*A) g h p ≠ 0) :
    PairedTriple A B 0 1 2 g h p ∨ PairedTriple A B 0 1 3 g h p ∨
    PairedTriple A B 0 2 3 g h p ∨ PairedTriple A B 1 2 3 g h p := by
  classical
  let B' : Matrix (Fin 3) (Fin 4) K := B.submatrix ![g,h,p] id
  let A' : Matrix (Fin 4) (Fin 3) K := A.submatrix id ![g,h,p]
  have he : (B'*A').det ≠ 0 := by
    have heq : B'*A' = (B*A).submatrix (![g,h,p] : Fin 3 → J) ![g,h,p] := rfl
    rwa [heq,tripleTerm_det]
  obtain ⟨f,hb,ha⟩ := MatroidGap.common_minor_of_det_mul_ne_zero B' A' he
  let S : Finset (Fin 4) := Finset.univ.map f
  have hcard : S.card=3 := by simp [S]
  have hc : (Finset.univ\S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hcard]
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hc
  have hmS : m ∉ S := by
    have hh : m∈Finset.univ\S := by rw [hm]; simp
    exact (Finset.mem_sdiff.mp hh).2
  have hfm (i : Fin 3) : f i ≠ m := by
    intro eq
    exact hmS (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let perm : Fin 3 → Fin 3 := fun i => Classical.choose (Fin.exists_succAbove_eq (hfm i))
  have hp (i : Fin 3) : m.succAbove (perm i) = f i :=
    Classical.choose_spec (Fin.exists_succAbove_eq (hfm i))
  have hpI : Function.Injective perm := by
    intro i j eq
    exact f.injective ((hp i).symm.trans ((congrArg m.succAbove eq).trans (hp j)))
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective perm ⟨hpI,Finite.injective_iff_surjective.mp hpI⟩
  have heA : A'.submatrix f id = (A'.submatrix m.succAbove id).submatrix e id := by
    ext i j
    change A' (f i) j = A' (m.succAbove (perm i)) j
    rw [hp]
  have heB : B'.submatrix id f = (B'.submatrix id m.succAbove).submatrix id e := by
    ext i j
    change B' i (f j) = B' i (m.succAbove (perm j))
    rw [hp]
  have hAm : (A'.submatrix m.succAbove id).det ≠ 0 := by
    rw [heA,Matrix.det_permute] at ha
    intro hz
    exact ha (by rw [hz,mul_zero])
  have hBm : (B'.submatrix id m.succAbove).det ≠ 0 := by
    rw [heB,Matrix.det_permute'] at hb
    intro hz
    exact hb (by rw [hz,mul_zero])
  fin_cases m
  · exact Or.inr (Or.inr (Or.inr ⟨hAm,hBm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hAm,hBm⟩))
  · exact Or.inr (Or.inl ⟨hAm,hBm⟩)
  · exact Or.inl ⟨hAm,hBm⟩

#print axioms tripleTerm_has_paired_rows
end SafeSerialFour
