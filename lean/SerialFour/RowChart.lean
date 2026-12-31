import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.TripleEndpoint
import SerialFour.MinimalAtoms

open Matrix
open scoped BigOperators Matrix

namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Simultaneous coordinate relabeling and reciprocal scaling. This
preserves the rectangular identity, the full Gram matrix, and all
paired prefix nonvanishing tests. -/
def chartA (A : Matrix (Fin 4) J K) (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) :
    Matrix (Fin 4) J K := Matrix.diagonal w * A.submatrix e id

def chartB (B : Matrix J (Fin 4) K) (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) :
    Matrix J (Fin 4) K := B.submatrix id e * Matrix.diagonal (fun i => (w i)⁻¹)

@[simp] theorem chartA_apply (A : Matrix (Fin 4) J K) (e : Equiv.Perm (Fin 4))
    (w : Fin 4 → K) (i : Fin 4) (d : J) :
    chartA A e w i d = w i * A (e i) d := by simp [chartA]

@[simp] theorem chartB_apply (B : Matrix J (Fin 4) K) (e : Equiv.Perm (Fin 4))
    (w : Fin 4 → K) (d : J) (i : Fin 4) :
    chartB B e w d i = B d (e i) * (w i)⁻¹ := by simp [chartB]

theorem chart_gram (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0) :
    chartB B e w * chartA A e w = B*A := by
  ext g h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _ = ∑ i : Fin 4, B g (e i) * A (e i) h := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [chartA_apply,chartB_apply]
      field_simp [hw i]
    _ = _ := Equiv.sum_comp e (fun i => B g i * A i h)

theorem chart_identity (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0) :
    chartA A e w * chartB B e w = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = w i * (A*B) (e i) (e j) * (w j)⁻¹ := by
      rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      simp only [chartA_apply,chartB_apply]
      ring
    _ = _ := by
      rw [hAB,Matrix.one_apply,Matrix.one_apply]
      by_cases he : i=j
      · subst j
        simp [hw i]
      · have he' := e.injective.ne he
        simp [he,he']

/-- Actual all-prefix lifting under the coordinate chart. -/
theorem chartFlag_lifts (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K)
    (hFlag : SerialFlag (chartA A e w) (chartB B e w)) : SerialFlag A B := by
  classical
  obtain ⟨r,d,h⟩ := hFlag
  let r' := r.trans e
  refine ⟨r',d,fun k hk => ?_⟩
  obtain ⟨ha,hb⟩ := h k hk
  have hA : (chartA A e w).submatrix (takeEmbedding r.toEmbedding k hk)
      (takeEmbedding d k hk) =
      Matrix.diagonal (fun i : Fin k => w (takeEmbedding r.toEmbedding k hk i)) *
        A.submatrix (takeEmbedding r'.toEmbedding k hk) (takeEmbedding d k hk) := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact chartA_apply _ _ _ _ _
  have hB : (chartB B e w).submatrix (takeEmbedding d k hk)
      (takeEmbedding r.toEmbedding k hk) =
      B.submatrix (takeEmbedding d k hk) (takeEmbedding r'.toEmbedding k hk) *
        Matrix.diagonal (fun i : Fin k => (w (takeEmbedding r.toEmbedding k hk i))⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact chartB_apply _ _ _ _ _
  rw [hA,Matrix.det_mul] at ha
  rw [hB,Matrix.det_mul] at hb
  exact ⟨fun hz => ha (by rw [hz,mul_zero]),fun hz => hb (by rw [hz,zero_mul])⟩

/-- Literal full paired endpoint transported to the scaled chart. -/
noncomputable def chartEndpoint [CharP K 3] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0)
    {g h : J} (E : PairEndpoint A B g h) :
    PairEndpoint (chartA A e w) (chartB B e w) g h := by
  have ha : (chartA A e w).submatrix id E.f =
      Matrix.diagonal w * (A.submatrix id E.f).submatrix e id := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact chartA_apply _ _ _ _ _
  have hb : (chartB B e w).submatrix E.f id =
      (B.submatrix E.f id).submatrix id e * Matrix.diagonal (fun i => (w i)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact chartB_apply _ _ _ _ _
  refine ⟨E.f,E.first,E.second,?_,?_⟩
  · rw [ha,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hw i))
      ((row_perm_det_ne_zero _ e).mpr E.detA)
  · rw [hb,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero ((col_perm_det_ne_zero _ e).mpr E.detB)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hw i)))

/-- A nonzero product at a charted coordinate is exactly a nonzero product
at the original relabeled coordinate. -/
theorem chart_active_at_iff (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0)
    (i : Fin 4) (d : J) :
    chartA A e w i d * chartB B e w d i ≠ 0 ↔ A (e i) d * B d (e i) ≠ 0 := by
  simp only [chartA_apply,chartB_apply,mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨_,ha⟩,hb,_⟩
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨hw i,ha⟩,hb,inv_ne_zero (hw i)⟩

theorem chart_no_denseB (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (e : Equiv.Perm (Fin 4)) (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0)
    (hSparse : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0) :
    ∀ d, (chartB B e w * chartA A e w) d d ≠ 0 → ∃ i, chartB B e w d i = 0 := by
  rw [chart_gram A B e w hw]
  intro d hd
  obtain ⟨i,hi⟩ := hSparse d hd
  exact ⟨e.symm i,by simp [hi]⟩

#print axioms chart_gram
#print axioms chart_identity
#print axioms chartFlag_lifts
#print axioms chartEndpoint
#print axioms chart_no_denseB

end SerialFour
