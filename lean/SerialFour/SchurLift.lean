import SerialFour.RankThreeAllField
import SerialFour.SafeCharFour
import SerialFour.FlagFour
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K : Type*} [Field K]

def firstSplit (n : ℕ) : (Unit ⊕ Fin n) ≃ Fin (n+1) :=
  Equiv.ofBijective (Sum.elim (fun _ => 0) Fin.succ) (by
    constructor
    · intro a b h
      cases a <;> cases b
      · congr
      · exact False.elim (Fin.succ_ne_zero _ h.symm)
      · exact False.elim (Fin.succ_ne_zero _ h)
      · exact congrArg Sum.inr (Fin.succ_inj.mp h)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨Sum.inl (),rfl⟩
      · exact ⟨Sum.inr j,rfl⟩)

@[simp] theorem firstSplit_inl (n : ℕ) (i : Unit) : firstSplit n (Sum.inl i)=0 := rfl
@[simp] theorem firstSplit_inr (n : ℕ) (i : Fin n) : firstSplit n (Sum.inr i)=i.succ := rfl

/-- Literal determinant factorization at a nonzero first pivot, with any size remainder. -/
theorem det_schur_first {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (h : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of (fun (i j : Fin n) =>
      M i.succ j.succ - (M i.succ 0 / M 0 0) * M 0 j.succ)).det := by
  let C : Matrix Unit Unit K := fun _ _ => M 0 0
  let E : Matrix Unit (Fin n) K := fun _ j => M 0 j.succ
  let F : Matrix (Fin n) Unit K := fun i _ => M i.succ 0
  let G : Matrix (Fin n) (Fin n) K := fun i j => M i.succ j.succ
  let ci : Matrix Unit Unit K := fun _ _ => (M 0 0)⁻¹
  letI : Invertible C := ⟨ci,
    by
      ext i j
      change (∑ t : Unit, (M 0 0)⁻¹ * M 0 0) = _
      simp [h,Matrix.one_apply],
    by
      ext i j
      change (∑ t : Unit, M 0 0 * (M 0 0)⁻¹) = _
      simp [h,Matrix.one_apply]⟩
  have he : M.submatrix (firstSplit n) (firstSplit n) = Matrix.fromBlocks C E F G := by
    ext i j
    cases i <;> cases j <;> rfl
  have hh : M.det = (Matrix.fromBlocks C E F G).det := by
    rw [←he,Matrix.det_submatrix_equiv_self]
  rw [hh,Matrix.det_fromBlocks₁₁,Matrix.det_unique]
  change M 0 0 * (G-F*ci*E).det = _
  have hmat : G-F*ci*E = Matrix.of (fun (i j : Fin n) =>
      M i.succ j.succ - (M i.succ 0 / M 0 0) * M 0 j.succ) := by
    ext i j
    change G i j - ((F*ci)*E) i j = _
    simp only [Matrix.mul_apply,Fintype.sum_unique]
    simp [G,F,ci,E,div_eq_mul_inv]
  rw [hmat]

variable {J : Type*}

/-- Insert a label in front of an ordering not containing that label. -/
def consEmbedding {T : Type*} {n : ℕ} (x : T) (f : Fin n ↪ T)
    (hx : ∀ i, x≠f i) : Fin (n+1) ↪ T :=
  ⟨Fin.cases x f,by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ b => exact False.elim (hx b h)
    | succ a =>
      cases j using Fin.cases with
      | zero => exact False.elim (hx a h.symm)
      | succ b => exact congrArg Fin.succ (f.injective h)⟩

@[simp] theorem consEmbedding_zero {T : Type*} {n : ℕ} (x : T) (f : Fin n ↪ T)
    (hx : ∀ i, x≠f i) : consEmbedding x f hx 0 = x := rfl
@[simp] theorem consEmbedding_succ {T : Type*} {n : ℕ} (x : T) (f : Fin n ↪ T)
    (hx : ∀ i, x≠f i) (j : Fin n) : consEmbedding x f hx j.succ = f j := rfl

theorem takeEmbedding_succ {T : Type*} {n k : ℕ} {x : T} {f : Fin n ↪ T}
    {hx : ∀ i, x≠f i} (hk : k+1≤n+1) (j : Fin k) :
    takeEmbedding (consEmbedding x f hx) (k+1) hk j.succ =
      takeEmbedding f k (by omega) j := by
  rfl

theorem takeEmbedding_zero_cons {T : Type*} {n k : ℕ} {x : T} {f : Fin n ↪ T}
    {hx : ∀ i, x≠f i} (hk : k+1≤n+1) :
    takeEmbedding (consEmbedding x f hx) (k+1) hk 0 = x := rfl

/-- Serial chains lift through any nonzero paired pivot via Schur complement.
The pivot donor is automatically excluded from the residual endpoint. -/
theorem serialFlag_lift_pivot {n : ℕ}
    (A : Matrix (Fin (n+1)) J K) (B : Matrix J (Fin (n+1)) K)
    (i : Fin (n+1)) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (hSer : SerialFlag (pivotA A i g) (pivotB B i g)) : SerialFlag A B := by
  obtain ⟨r,d,hd⟩ := hSer
  have hg : ∀ j, g≠d j := by
    intro j he
    have hh := (hd n (by omega)).1
    have hdet : ((pivotA A i g).submatrix r d).det ≠ 0 := hh
    have hzero : ((pivotA A i g).submatrix r d).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (j := j)
      intro k
      change pivotA A i g (r k) (d j) = 0
      rw [←he,pivotA_self A i g ha]
    exact hdet hzero
  let rr : Fin n ↪ Fin (n+1) := ⟨fun j => i.succAbove (r j),
    fun a b h => r.injective (Fin.succAbove_right_injective h)⟩
  let rr' := consEmbedding i rr (fun j => Ne.symm (i.succAbove_ne (r j)))
  let r' : Equiv.Perm (Fin (n+1)) := Equiv.ofBijective rr'
    ⟨rr'.injective,Finite.injective_iff_surjective.mp rr'.injective⟩
  let d' := consEmbedding g d hg
  refine ⟨r',d',?_⟩
  intro k hk
  cases k with
  | zero => simp [Matrix.det_fin_zero]
  | succ k =>
    have hk' : k≤n := by omega
    let MA := A.submatrix (takeEmbedding r'.toEmbedding (k+1) hk) (takeEmbedding d' (k+1) hk)
    let MB := B.submatrix (takeEmbedding d' (k+1) hk) (takeEmbedding r'.toEmbedding (k+1) hk)
    have hMA₀ : MA 0 0 = A i g := rfl
    have hMB₀ : MB 0 0 = B g i := rfl
    have heA := det_schur_first MA (hMA₀.symm ▸ ha)
    have heB := det_schur_first MB (hMB₀.symm ▸ hb)
    have hAeq : Matrix.of (fun a b : Fin k =>
        MA a.succ b.succ - MA a.succ 0 / MA 0 0 * MA 0 b.succ) =
        (pivotA A i g).submatrix (takeEmbedding r.toEmbedding k hk') (takeEmbedding d k hk') := by
      ext a b
      rfl
    have hBeq : Matrix.of (fun a b : Fin k =>
        MB a.succ b.succ - MB a.succ 0 / MB 0 0 * MB 0 b.succ) =
        (pivotB B i g).submatrix (takeEmbedding d k hk') (takeEmbedding r.toEmbedding k hk') := by
      ext a b
      change B (d (Fin.castLE hk' a)) (i.succAbove (r (Fin.castLE hk' b))) -
        B (d (Fin.castLE hk' a)) i / B g i * B g (i.succAbove (r (Fin.castLE hk' b))) =
        B (d (Fin.castLE hk' a)) (i.succAbove (r (Fin.castLE hk' b))) -
        B (d (Fin.castLE hk' a)) i * (B g (i.succAbove (r (Fin.castLE hk' b))) / B g i)
      ring
    rw [hAeq,hMA₀] at heA
    rw [hBeq,hMB₀] at heB
    exact ⟨heA.symm ▸ mul_ne_zero ha (hd k hk').1,heB.symm ▸ mul_ne_zero hb (hd k hk').2⟩

theorem pivot_identity_of_pure {n : ℕ} [Fintype J]
    (A : Matrix (Fin (n+1)) J K) (B : Matrix J (Fin (n+1)) K)
    (hAB : A*B=1) (i : Fin (n+1)) (g : J)
    (hpure : (∀ j≠i,A j g=0) ∨ (∀ j≠i,B g j=0)) :
    pivotA A i g * pivotB B i g = 1 := by
  ext j l
  rw [pivot_product_apply A B hAB]
  rcases hpure with h|h
  · simp [h _ (i.succAbove_ne j),Matrix.one_apply]
  · simp [h _ (i.succAbove_ne l),Matrix.one_apply]

theorem serial4_of_pure_active [Fintype J]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (hpure : (∀ j≠i,A j g=0) ∨ (∀ j≠i,B g j=0)) : SerialFlag A B :=
  serialFlag_lift_pivot A B i g ha hb (rectangular_serial_three_allField _ _
    (pivot_identity_of_pure A B hAB i g hpure))

end
end SerialFour

#print axioms SerialFour.det_schur_first
#print axioms SerialFour.serialFlag_lift_pivot
#print axioms SerialFour.serial4_of_pure_active
