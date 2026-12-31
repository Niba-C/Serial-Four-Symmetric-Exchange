import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseTriple
import SafeSerialFour.PrincipalCycle

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def omitA3 (A : Matrix (Fin 4) J K) (f : Fin 4 ↪ J) (i j : Fin 4) :
    Matrix (Fin 3) (Fin 3) K := A.submatrix i.succAbove (f ∘ j.succAbove)
def omitB3 (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J) (i j : Fin 4) :
    Matrix (Fin 3) (Fin 3) K := B.submatrix (f ∘ j.succAbove) i.succAbove

theorem exists_third3 (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hne rfl) |
    exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

theorem no_localReach_of_endpoint [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hNo : ¬SerialFlag A B)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (r d : Fin 4) (hAr : (omitA3 A f r d).det≠0) (hBr : (omitB3 B f r d).det≠0) :
    ∀ i j g h, ¬LocalReach3 (omitA3 A f r d) (omitB3 B f r d) i j g h := by
  intro i j g h hr
  obtain ⟨hij,hgh⟩ := localReach3_ne hr
  obtain ⟨k,hik,hjk⟩ := exists_third3 i j hij
  obtain ⟨l,hgl,hhl⟩ := exists_third3 g h hgh
  let I := r.succAbove i
  let J' := r.succAbove j
  let K' := r.succAbove k
  let G := f (d.succAbove g)
  let H := f (d.succAbove h)
  let L := f (d.succAbove l)
  let D := f d
  have hIJ : I≠J' := fun hh => hij (Fin.succAbove_right_injective hh)
  have hIK : I≠K' := fun hh => hik (Fin.succAbove_right_injective hh)
  have hJK : J'≠K' := fun hh => hjk (Fin.succAbove_right_injective hh)
  have hIr : I≠r := Fin.succAbove_ne _ _
  have hJr : J'≠r := Fin.succAbove_ne _ _
  have hKr : K'≠r := Fin.succAbove_ne _ _
  have h3A := det_reorder3_ne _ hAr hij hik hjk hgh hgl hhl
  have h3B := det_reorder3_ne _ hBr hgh hgl hhl hij hik hjk
  have heA : (omitA3 A f r d).submatrix ![i,j,k] ![g,h,l] =
      A.submatrix ![I,J',K'] ![G,H,L] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have heB : (omitB3 B f r d).submatrix ![g,h,l] ![i,j,k] =
      B.submatrix ![G,H,L] ![I,J',K'] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have h3 : PairedTriple A B I J' K' G H L := ⟨heA ▸ h3A,heB ▸ h3B⟩
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four
    (d.succAbove g) (d.succAbove h) (d.succAbove l) d
    (fun hh=>hgh (Fin.succAbove_right_injective hh))
    (fun hh=>hgl (Fin.succAbove_right_injective hh)) (Fin.succAbove_ne _ _)
    (fun hh=>hhl (Fin.succAbove_right_injective hh)) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have heA4 : (A.submatrix id f).submatrix id e = A.submatrix id ![G,H,L,D] := by
    ext a b
    fin_cases b <;> simp [Matrix.submatrix_apply,he0,he1,he2,he3,G,H,L,D]
  have heB4 : (B.submatrix f id).submatrix e id = B.submatrix ![G,H,L,D] id := by
    ext a b
    fin_cases a <;> simp [Matrix.submatrix_apply,he0,he1,he2,he3,G,H,L,D]
  have h4 : PairedFull A B G H L D :=
    ⟨heA4 ▸ (col_perm_det_ne_zero _ e).mpr hA,heB4 ▸ (row_perm_det_ne_zero _ e).mpr hB⟩
  have hr' : (framePair A B G H).Reach I J' :=
    ⟨mul_ne_zero hr.1 hr.2.1,by
      rcases hr.2.2 with h|h|h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩
  exact hNo (serialFlag_of_reached_chain4 hIJ hIK hIr hJK hJr hKr hr' h3 h4)

/-- Inverse entry nonzero is exactly nonsingularity of its complementary minor. -/
theorem inverse_entry_ne_zero_iff {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hM : M.det≠0) (i j : Fin (n+1)) :
    M⁻¹ i j ≠ 0 ↔ (M.submatrix j.succAbove i.succAbove).det ≠ 0 := by
  rw [Matrix.nonsing_inv_apply M (isUnit_iff_ne_zero.mpr hM)]
  change ((↑((isUnit_iff_ne_zero.mpr hM).unit)⁻¹:K) * Matrix.adjugate M i j) ≠0 ↔ _
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [mul_ne_zero_iff]
  have ha : ((↑((isUnit_iff_ne_zero.mpr hM).unit)⁻¹:K))≠0 := Units.ne_zero _
  have hb : (-1:K)^((j:ℕ)+(i:ℕ)) ≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact ⟨fun h=>h.2.2,fun h=>⟨ha,hb,h⟩⟩

theorem inverse_pair_ne_zero_iff
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (i j : Fin 4) :
    ((A.submatrix id f)⁻¹ j i ≠ 0 ∧ (B.submatrix f id)⁻¹ i j ≠ 0) ↔
      (omitA3 A f i j).det≠0 ∧ (omitB3 B f i j).det≠0 := by
  rw [inverse_entry_ne_zero_iff _ hA,inverse_entry_ne_zero_iff _ hB]
  rfl

/-- Full endpoints with a dense-local donor cannot have both inverse
entries nonzero for the corresponding omitted row and donor. -/
theorem inverse_inactive_of_dense_local [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hNo : ¬SerialFlag A B)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (i j : Fin 4) (g : Fin 3)
    (hDense : (∀ r : Fin 3, A (i.succAbove r) (f (j.succAbove g)) *
      B (f (j.succAbove g)) (i.succAbove r) ≠ 0) ∨
      ∃ r s t : Fin 3, r≠s ∧ r≠t ∧ s≠t ∧
      A (i.succAbove r) (f (j.succAbove g)) * B (f (j.succAbove g)) (i.succAbove r) ≠ 0 ∧
      A (i.succAbove s) (f (j.succAbove g)) * B (f (j.succAbove g)) (i.succAbove s) ≠ 0 ∧
      (A (i.succAbove t) (f (j.succAbove g))≠0 ∨ B (f (j.succAbove g)) (i.succAbove t)≠0)) :
    (A.submatrix id f)⁻¹ j i * (B.submatrix f id)⁻¹ i j = 0 := by
  by_contra hn
  obtain ⟨ha,hb⟩ := (inverse_pair_ne_zero_iff A B f hA hB i j).mp (mul_ne_zero_iff.mp hn)
  have hNoR := no_localReach_of_endpoint A B hNo f hA hB i j ha hb
  rcases hDense with hD | ⟨r,s,t,hrs,hrt,hst,hr,hs,ht⟩
  · obtain ⟨a,b,c,hR⟩ := dense_local3_reach_all _ _ ha hb (g:=g) hD
    exact hNoR a b g c hR
  · obtain ⟨a,b,c,hR⟩ := dense_local3_reach_two _ _ ha hb (g:=g) hrs hrt hst hr hs ht
    exact hNoR a b g c hR

end
end SafeSerialFour

#print axioms SafeSerialFour.no_localReach_of_endpoint
#print axioms SafeSerialFour.inverse_pair_ne_zero_iff
#print axioms SafeSerialFour.inverse_inactive_of_dense_local
