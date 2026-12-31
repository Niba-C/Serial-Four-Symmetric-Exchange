import SerialFour.CharThreeResidualDense
import SerialFour.RankThreeFlag
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def chart3A (X : Matrix (Fin 3) J K) (e : Equiv.Perm (Fin 3)) (p : Fin 3→K) :
    Matrix (Fin 3) J K := Matrix.diagonal p * X.submatrix e id
def chart3B (Y : Matrix J (Fin 3) K) (e : Equiv.Perm (Fin 3)) (q : Fin 3→K) :
    Matrix J (Fin 3) K := Y.submatrix id e * Matrix.diagonal q

@[simp] theorem chart3A_entry (X : Matrix (Fin 3) J K) (e : Equiv.Perm (Fin 3))
    (p : Fin 3→K) (i : Fin 3) (d : J) : chart3A X e p i d=p i*X (e i) d := by simp [chart3A]
@[simp] theorem chart3B_entry (Y : Matrix J (Fin 3) K) (e : Equiv.Perm (Fin 3))
    (q : Fin 3→K) (d : J) (i : Fin 3) : chart3B Y e q d i=Y d (e i)*q i := by simp [chart3B]

theorem chart3_prod_entry (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (e : Equiv.Perm (Fin 3)) (p q : Fin 3→K) (i j : Fin 3) :
    (chart3A X e p*chart3B Y e q) i j = p i*(X*Y) (e i) (e j)*q j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  simp only [chart3A_entry,chart3B_entry]
  ring

theorem chart3_flag_lifts (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (e : Equiv.Perm (Fin 3)) (p q : Fin 3→K)
    (hF : SerialFlag (chart3A X e p) (chart3B Y e q)) : SerialFlag X Y := by
  classical
  obtain ⟨r,d,hF⟩ := hF
  let r' := r.trans e
  refine ⟨r',d,?_⟩
  intro k hk
  obtain ⟨ha,hb⟩ := hF k hk
  have hA : (chart3A X e p).submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk) =
      Matrix.diagonal (fun i : Fin k=>p (takeEmbedding r.toEmbedding k hk i)) *
        X.submatrix (takeEmbedding r'.toEmbedding k hk) (takeEmbedding d k hk) := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact chart3A_entry _ _ _ _ _
  have hB : (chart3B Y e q).submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk) =
      Y.submatrix (takeEmbedding d k hk) (takeEmbedding r'.toEmbedding k hk) *
        Matrix.diagonal (fun i : Fin k=>q (takeEmbedding r.toEmbedding k hk i)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact chart3B_entry _ _ _ _ _
  rw [hA,Matrix.det_mul] at ha
  rw [hB,Matrix.det_mul] at hb
  exact ⟨fun hz=>ha (by rw [hz,mul_zero]),fun hz=>hb (by rw [hz,zero_mul])⟩

theorem row_perm_ne (M : Matrix (Fin 3) (Fin 3) K) (e : Equiv.Perm (Fin 3)) (h : M.det≠0) :
    (M.submatrix e id).det≠0 := by
  rw [Matrix.det_permute]
  have hs : (↑(↑(Equiv.Perm.sign e):ℤ):K)≠0 :=
    Units.ne_zero (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign e))
  exact mul_ne_zero hs h

theorem col_perm_ne (M : Matrix (Fin 3) (Fin 3) K) (e : Equiv.Perm (Fin 3)) (h : M.det≠0) :
    (M.submatrix id e).det≠0 := by
  have ht := row_perm_ne M.transpose e (by simpa using h)
  have he : (M.transpose.submatrix e id).transpose=M.submatrix id e := by
    ext i j
    rfl
  rw [←he,Matrix.det_transpose]
  exact ht

theorem viable3_chart (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (e : Equiv.Perm (Fin 3)) (p q : Fin 3→K) (hp : ∀i,p i≠0) (hq : ∀i,q i≠0)
    (hV : Viable3 X Y) : Viable3 (chart3A X e p) (chart3B Y e q) := by
  intro g hg
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hg
  rw [chart3A_entry] at hi
  rw [chart3B_entry] at hj
  obtain ⟨h,l,hC⟩ := hV g ⟨⟨e i,(mul_ne_zero_iff.mp hi).2⟩,⟨e j,(mul_ne_zero_iff.mp hj).1⟩⟩
  have heA : (chart3A X e p).submatrix id ![g,h,l] =
      Matrix.diagonal p * (X.submatrix id ![g,h,l]).submatrix e id := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact chart3A_entry _ _ _ _ _
  have heB : (chart3B Y e q).submatrix ![g,h,l] id =
      (Y.submatrix ![g,h,l] id).submatrix id e * Matrix.diagonal q := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact chart3B_entry _ _ _ _ _
  refine ⟨h,l,?_,?_⟩
  · unfold detA3
    rw [heA,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)) (row_perm_ne _ e hC.1)
  · unfold detB3
    rw [heB,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (col_perm_ne _ e hC.2) (Finset.prod_ne_zero_iff.mpr (fun i _=>hq i))

theorem inv_unique_left {M N : Matrix (Fin 3) (Fin 3) K} (h : N*M=1) : N=M⁻¹ := by
  have hM := Matrix.det_ne_zero_of_left_inverse h
  calc
    N=N*1 := (Matrix.mul_one N).symm
    _=N*(M*M⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]
    _=M⁻¹ := by rw [←Matrix.mul_assoc,h,Matrix.one_mul]

theorem trace_chart (X : Matrix (Fin 3) J K) (Y : Matrix J (Fin 3) K)
    (hDet : (X*Y).det≠0)
    (hTrace : ∀d,donorTrace ((X*Y)⁻¹*X) Y d=0)
    (e : Equiv.Perm (Fin 3)) (p q : Fin 3→K) (hp : ∀i,p i≠0) (hq : ∀i,q i≠0) :
    ∀ d, donorTrace ((chart3A X e p*chart3B Y e q)⁻¹*chart3A X e p) (chart3B Y e q) d=0 := by
  let M := X*Y
  let N := M⁻¹
  let R : Matrix (Fin 3) (Fin 3) K := fun i j=>(q i)⁻¹*N (e i) (e j)*(p j)⁻¹
  have hNM : N*M=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)
  have hR : R*(chart3A X e p*chart3B Y e q)=1 := by
    ext i j
    rw [Matrix.mul_apply]
    calc
      _ = (q i)⁻¹*(N*M) (e i) (e j)*q j := by
        rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
        rw [←Equiv.sum_comp e (fun k => (q i)⁻¹*(N (e i) k*M k (e j))*q j)]
        apply Finset.sum_congr rfl
        intro k _
        unfold R M
        rw [chart3_prod_entry]
        field_simp [hp k] <;> ring
      _ = _ := by
        rw [hNM,Matrix.one_apply,Matrix.one_apply]
        by_cases hij : i=j
        · subst j
          simp [hq]
        · simp [hij,e.injective.ne hij]
  have hInv : R=(chart3A X e p*chart3B Y e q)⁻¹ := inv_unique_left hR
  intro d
  rw [←hInv,donorTrace]
  have hRX (i : Fin 3) : (R*chart3A X e p) i d = (q i)⁻¹*(N*X) (e i) d := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    rw [←Equiv.sum_comp e (fun k=>(q i)⁻¹*(N (e i) k*X k d))]
    apply Finset.sum_congr rfl
    intro k _
    unfold R
    rw [chart3A_entry]
    field_simp [hp k] <;> ring
  calc
    _ = ∑ i : Fin 3,(N*X) (e i) d*Y d (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRX,chart3B_entry]
      field_simp [hq i]
    _ = ∑ i : Fin 3,(N*X) i d*Y d i := Equiv.sum_comp e (fun i=>(N*X) i d*Y d i)
    _ = 0 := hTrace d

theorem serialFlag3_of_serial3 (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (h : Serial3 A B) : SerialFlag A B :=
  serialFlag_three_of_pivot A B h

theorem serialFlag_transpose_lift (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (h : SerialFlag B.transpose A.transpose) : SerialFlag A B := by
  obtain ⟨r,d,h⟩ := h
  refine ⟨r,d,?_⟩
  intro k hk
  obtain ⟨hA,hB⟩ := h k hk
  constructor
  · have he : (A.transpose.submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk)).transpose =
        A.submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk) := by
      ext i j
      rfl
    rw [←he,Matrix.det_transpose]
    exact hB
  · have he : (B.transpose.submatrix (takeEmbedding r.toEmbedding k hk) (takeEmbedding d k hk)).transpose =
        B.submatrix (takeEmbedding d k hk) (takeEmbedding r.toEmbedding k hk) := by
      ext i j
      rfl
    rw [←he,Matrix.det_transpose]
    exact hA

theorem trace_transpose (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hDet : (A*B).det≠0) (hTrace : ∀d,donorTrace ((A*B)⁻¹*A) B d=0) :
    (B.transpose*A.transpose).det≠0 ∧
    ∀d,donorTrace ((B.transpose*A.transpose)⁻¹*B.transpose) A.transpose d=0 := by
  have hEq : B.transpose*A.transpose=(A*B).transpose := (Matrix.transpose_mul A B).symm
  have hInv : ((A*B)⁻¹).transpose=(B.transpose*A.transpose)⁻¹ := by
    apply inv_unique_left
    rw [hEq,←Matrix.transpose_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet),Matrix.transpose_one]
  constructor
  · rw [hEq,Matrix.det_transpose]
    exact hDet
  · intro d
    rw [←hInv]
    have ht := hTrace d
    unfold donorTrace at ht ⊢
    simp only [Matrix.mul_apply,Matrix.transpose_apply] at ht ⊢
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ((A*B)⁻¹ j i * B d j) * A i d := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
      _ = 0 := by
        rw [Finset.sum_comm]
        have hEq' : (∑ j : Fin 3, ∑ i : Fin 3, ((A*B)⁻¹ j i * B d j)*A i d) =
          ∑ j : Fin 3, (∑ i : Fin 3, (A*B)⁻¹ j i*A i d)*B d j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hEq',ht]

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.trace_chart
