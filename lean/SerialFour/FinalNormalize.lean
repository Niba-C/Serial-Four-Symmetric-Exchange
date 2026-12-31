import SerialFour.RowChart
import SerialFour.CharThreeScalar
import SerialFour.FinalRadical

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem chart_active_iff (e : Equiv.Perm (Fin 4)) (w : Fin 4→K) (hw : ∀ i,w i≠0) (d : J) :
    IsActive (chartA A e w) (chartB B e w) d ↔ IsActive A B d := by
  constructor
  · rintro ⟨i,hi,hj⟩
    have he := (chart_active_at_iff A B e w hw i d).mp (mul_ne_zero hi hj)
    exact ⟨e i,(mul_ne_zero_iff.mp he).1,(mul_ne_zero_iff.mp he).2⟩
  · rintro ⟨i,hi,hj⟩
    have he : chartA A e w (e.symm i) d*chartB B e w d (e.symm i)≠0 :=
      (chart_active_at_iff A B e w hw (e.symm i) d).mpr (by simpa using mul_ne_zero hi hj)
    exact ⟨e.symm i,(mul_ne_zero_iff.mp he).1,(mul_ne_zero_iff.mp he).2⟩

theorem chart_minimum (hMin : MinimumFailure A B) (e : Equiv.Perm (Fin 4))
    (w : Fin 4→K) (hw : ∀ i,w i≠0) :
    MinimumFailure (chartA A e w) (chartB B e w) := by
  refine ⟨chart_identity A B hMin.1 e w hw,?_,hMin.2.2⟩
  intro hFlag
  exact minimum_noFlag A B hMin (chartFlag_lifts A B e w hFlag)

theorem chart_centered_iff (e : Equiv.Perm (Fin 4)) (w : Fin 4→K)
    (hw : ∀ i,w i≠0) (d : J) (i : Fin 4) :
    Centered (chartA A e w) (chartB B e w) d i ↔ Centered A B d (e i) := by
  constructor
  · intro h
    refine ⟨(chart_active_at_iff A B e w hw i d).mp h.1,?_⟩
    intro j hj
    have he := h.2 (e.symm j) ((chart_active_at_iff A B e w hw (e.symm j) d).mpr (by simpa using hj))
    exact (e.apply_symm_apply j).symm.trans (congrArg e he)
  · intro h
    exact ⟨(chart_active_at_iff A B e w hw i d).mpr h.1,fun j hj=>e.injective (h.2 (e j) ((chart_active_at_iff A B e w hw j d).mp hj))⟩

theorem chart_N1 (e : Equiv.Perm (Fin 4)) (w : Fin 4→K) (hw : ∀ i,w i≠0)
    (hN1 : N1Frame A B) : N1Frame (chartA A e w) (chartB B e w) := by
  intro d hd
  obtain ⟨i,hi⟩ := hN1 d ((chart_active_iff A B e w hw d).mp hd)
  exact ⟨e.symm i,(chart_centered_iff A B e w hw d (e.symm i)).mpr (by simpa using hi)⟩

theorem chart_activeSet (e : Equiv.Perm (Fin 4)) (w : Fin 4→K) (hw : ∀ i,w i≠0) :
    activeSet (chartA A e w) (chartB B e w)=activeSet A B := by
  ext d
  simp only [mem_activeSet]
  exact chart_active_iff A B e w hw d

theorem chart_ranks (e : Equiv.Perm (Fin 4)) (w : Fin 4→K) (hw : ∀ i,w i≠0) :
    Module.finrank K (colSpace (chartA A e w) (chartB B e w))=Module.finrank K (colSpace A B) ∧
    Module.finrank K (rowSpace (chartA A e w) (chartB B e w))=Module.finrank K (rowSpace A B) := by
  rw [col_rank_eq,row_rank_eq,col_rank_eq,row_rank_eq,chart_activeSet A B e w hw]
  let S := activeSet A B
  constructor
  · have he : columnBlock (chartA A e w) S =
        Matrix.diagonal w*(columnBlock A S).submatrix e id := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact chartA_apply A e w i j.val
    rw [he,Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _=>hw i)))]
    exact Matrix.rank_submatrix (columnBlock A S) e (Equiv.refl ↥S)
  · have he : rowBlock (chartB B e w) S =
        (rowBlock B S).submatrix id e * Matrix.diagonal (fun i=>(w i)⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal]
      exact chartB_apply B e w i.val j
    rw [he,Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _=>inv_ne_zero (hw i))))]
    exact Matrix.rank_submatrix (rowBlock B S) (Equiv.refl ↥S) e

/-- The dense radical is normalized to the all-ones vector by actual
diagonal conjugation. All active columns then vanish on a level class
of z, and all active rows have sum zero. -/
theorem normalized_plane_of_dense_radical [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (R : RadicalPlane A B) (hDense : ∀ i,R.P.u i≠0) :
    Nonempty (NormalizedPlane (chartA A (Equiv.refl _) (fun i=>(R.P.u i)⁻¹))
      (chartB B (Equiv.refl _) (fun i=>(R.P.u i)⁻¹))) := by
  let e := Equiv.refl (Fin 4)
  let w : Fin 4→K := fun i=>(R.P.u i)⁻¹
  have hw : ∀ i,w i≠0 := fun i=>inv_ne_zero (hDense i)
  let A' := chartA A e w
  let B' := chartB B e w
  let z : Vec := fun i=>R.P.v i/R.P.u i
  have hMin' := chart_minimum A B hMin e w hw
  have hN1' := chart_N1 A B e w hw hN1
  obtain ⟨hRankA,hRankB⟩ := chart_ranks A B e w hw
  have hSame (i j : Fin 4) (h : z i=z j) : R.P.Same i j := by
    unfold PlaneBasis.Same
    dsimp [z] at h
    field_simp [hDense i,hDense j] at h
    linear_combination -h
  have hCol (d : J) (hd : IsActive A' B' d) :
      ∃ a b : K,b≠0∧∀ i,A' i d=a+b*z i := by
    have hd' := (chart_active_iff A B e w hw d).mp hd
    obtain ⟨a,b,hspan⟩ := R.P.span (fun i=>A i d) (col_mem A B hd')
    have hb : b≠0 := by
      intro he
      apply R.col_not_radical d hd'
      exact ⟨a,fun i=>by simp [hspan,he]⟩
    refine ⟨a,b,hb,fun i=>?_⟩
    simp [A',e,w,hspan,z]
    field_simp [hDense i]
  refine ⟨⟨z,hRankA.trans R.rankA,hRankB.trans R.rankB,hN1',?_,?_,?_,?_⟩⟩
  · refine ⟨R.P.r,R.P.s,?_⟩
    intro he
    exact R.P.minor (sub_eq_zero.mpr (hSame _ _ he))
  · intro i j k hij hik hjk h1 h2
    exact PlaneBasis.no_three_same A B hMin hN1 R.P hij hik hjk (hSame i j h1) (hSame i k h2)
  · intro d hd
    obtain ⟨i,hi⟩ := hN1' d hd
    obtain ⟨a,b,hb,hspan⟩ := hCol d hd
    obtain ⟨j,hj⟩ := centered_col_no_dense A' B' hMin' hi
    have h0 := hspan j
    rw [hj] at h0
    have hc : ∀ k,A' k d=b*(z k-z j) := by
      intro k
      rw [hspan k]
      linear_combination -h0
    have hz : z i≠z j := by
      intro he
      apply (mul_ne_zero_iff.mp hi.1).1
      change A' i d=0
      rw [hc i,he,sub_self,mul_zero]
    exact ⟨i,j,b,hi,hz,hb,hc⟩
  · intro d hd
    have hd' := (chart_active_iff A B e w hw d).mp hd
    simpa [B',e,w] using R.row_annihilates d hd'

#print axioms chart_ranks
#print axioms normalized_plane_of_dense_radical
end
end SerialFour.FinalRanks
