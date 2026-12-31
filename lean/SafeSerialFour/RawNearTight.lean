import SafeSerialFour.LiftNearTight
import SafeSerialFour.RawRankCut
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace SafeSerialFour
open MatroidGap

variable {K R N : Type} [Field K] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N]

abbrev PairLabels (R N : Type) := Unit ⊕ ((R ⊕ N) ⊕ Unit)

def pairRef (r : Unit ⊕ R) : PairLabels R N :=
  Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl (Sum.inl i))) r

def pairFirst : PairLabels R N := Sum.inl ()
def pairSecond : PairLabels R N := Sum.inr (Sum.inr ())

/-- Near-tight rank witness in the unnormalized actual split-label frame,
with the fixed pair given by its two designated original labels.
The two nonproportionality hypotheses express independence after each
factor contracts the first label. -/
theorem raw_absent_pair_near_tight
    (A : Matrix (Unit ⊕ R) (PairLabels R N) K)
    (B : Matrix (PairLabels R N) (Unit ⊕ R) K)
    (hA : (A.submatrix id (pairRef (N := N))).det ≠ 0)
    (hB : (B.submatrix (pairRef (N := N)) id).det ≠ 0)
    (hna : ¬ ∃ c : K, ∀ i, A i pairSecond = c * A i pairFirst)
    (hnb : ¬ ∃ c : K, ∀ i, B pairSecond i = c * B pairFirst i)
    (hNo : ∀ f : (Unit ⊕ R) ↪ PairLabels R N,
      pairFirst ∈ Set.range f → pairSecond ∈ Set.range f →
      ¬ ((A.submatrix id f).det ≠ 0 ∧ (B.submatrix f id).det ≠ 0)) :
    ∃ S T : Finset (PairLabels R N),
      S ∪ T = Finset.univ ∧ S ∩ T = {pairFirst,pairSecond} ∧
      2 ≤ (columnBlock A S).rank ∧ 2 ≤ (rowBlock B T).rank ∧
      (columnBlock A S).rank + (rowBlock B T).rank = Fintype.card R + 2 := by
  classical
  let C := A.submatrix id (pairRef (N := N))
  let D := B.submatrix (pairRef (N := N)) id
  let A₀ := C⁻¹ * A
  let B₀ := B * D⁻¹
  have hCA : A₀.submatrix id (pairRef (N := N)) = 1 := by
    rw [show A₀.submatrix id (pairRef (N := N)) = C⁻¹ * C from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
    exact Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hA)
  have hDB : B₀.submatrix (pairRef (N := N)) id = 1 := by
    rw [show B₀.submatrix (pairRef (N := N)) id = D * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
    exact Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hB)
  let Ar : Matrix R ((R ⊕ N) ⊕ Unit) K := A₀.submatrix Sum.inr Sum.inr
  let Br : Matrix ((R ⊕ N) ⊕ Unit) R K := B₀.submatrix Sum.inr Sum.inr
  let a : Matrix R N K := Ar.submatrix id otherLabel
  let b : Matrix N R K := Br.submatrix otherLabel id
  let u : Matrix R Unit K := Ar.submatrix id Sum.inr
  let v : Matrix Unit R K := Br.submatrix Sum.inr id
  let Ctop : Matrix Unit ((R ⊕ N) ⊕ Unit) K := A₀.submatrix Sum.inl Sum.inr
  let Dleft : Matrix ((R ⊕ N) ⊕ Unit) Unit K := B₀.submatrix Sum.inr Sum.inl
  have hrA : fullA a u = Ar := by
    ext i d
    rcases d with (r | n) | e
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inr i) (Sum.inr r)) hCA
      simpa [pairRef,fullA_basis,Matrix.one_apply,Ar] using h.symm
    · rfl
    · rfl
  have hrB : fullB b v = Br := by
    ext d i
    rcases d with (r | n) | e
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inr r) (Sum.inr i)) hDB
      simpa [pairRef,fullB_basis,Matrix.one_apply,Br] using h.symm
    · rfl
    · rfl
  have hAfull : upperUnit Ctop (fullA a u) = A₀ := by
    rw [hrA]
    ext i d
    rcases i with i|i <;> rcases d with d|d
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inl i) (Sum.inl d)) hCA
      simpa [upperUnit,pairRef,Matrix.one_apply] using h.symm
    · rfl
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inr i) (Sum.inl d)) hCA
      simpa [upperUnit,pairRef,Matrix.one_apply] using h.symm
    · rfl
  have hBfull : lowerUnit Dleft (fullB b v) = B₀ := by
    rw [hrB]
    ext d i
    rcases d with d|d <;> rcases i with i|i
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inl d) (Sum.inl i)) hDB
      simpa [lowerUnit,pairRef,Matrix.one_apply] using h.symm
    · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
        M (Sum.inl d) (Sum.inr i)) hDB
      simpa [lowerUnit,pairRef,Matrix.one_apply] using h.symm
    · rfl
    · rfl
  have hNo₀ : ∀ f : (Unit ⊕ R) ↪ PairLabels R N,
      Sum.inl () ∈ Set.range f → Sum.inr (Sum.inr ()) ∈ Set.range f →
      ¬ (((upperUnit Ctop (fullA a u)).submatrix id f).det ≠ 0 ∧
      ((lowerUnit Dleft (fullB b v)).submatrix f id).det ≠ 0) := by
    intro f hf hg hh
    apply hNo f hf hg
    obtain ⟨hx,hy⟩ := hh
    rw [hAfull,show A₀.submatrix id f = C⁻¹ * A.submatrix id f from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.det_mul] at hx
    rw [hBfull,show B₀.submatrix f id = B.submatrix f id * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.det_mul] at hy
    exact ⟨fun h => hx (by rw [h,mul_zero]),fun h => hy (by rw [h,zero_mul])⟩
  have hRestoreA : C * A₀ = A := by
    change C * (C⁻¹ * A) = A
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mul]
  have hRestoreB : B₀ * D = B := by
    change B * D⁻¹ * D = B
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hB),
      Matrix.mul_one]
  have hu : ∃ i, u i () ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hna
    let c := A₀ (Sum.inl ()) pairSecond
    have hp (i : Unit ⊕ R) : A₀ i pairSecond = c * A₀ i pairFirst := by
      rcases i with i|i
      · cases i
        have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
          M (Sum.inl ()) (Sum.inl ())) hCA
        have he : A₀ (Sum.inl ()) pairFirst = 1 := by exact h
        simp [c,he]
      · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
          M (Sum.inr i) (Sum.inl ())) hCA
        have he : A₀ (Sum.inr i) pairFirst = 0 := by exact h
        have hh : A₀ (Sum.inr i) pairSecond = 0 := hn i
        simp [he,hh]
    refine ⟨c,fun i => ?_⟩
    rw [← hRestoreA,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j]
    ring
  have hv : ∃ i, v () i ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hnb
    let c := B₀ pairSecond (Sum.inl ())
    have hp (i : Unit ⊕ R) : B₀ pairSecond i = c * B₀ pairFirst i := by
      rcases i with i|i
      · cases i
        have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
          M (Sum.inl ()) (Sum.inl ())) hDB
        have he : B₀ pairFirst (Sum.inl ()) = 1 := by exact h
        simp [c,he]
      · have h := congrArg (fun M : Matrix (Unit ⊕ R) (Unit ⊕ R) K =>
          M (Sum.inl ()) (Sum.inr i)) hDB
        have he : B₀ pairFirst (Sum.inr i) = 0 := by exact h
        have hh : B₀ pairSecond (Sum.inr i) = 0 := hn i
        simp [he,hh]
    refine ⟨c,fun i => ?_⟩
    rw [← hRestoreB,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j]
    ring
  obtain ⟨S,T,hunion,hinter,hx,hy,hr⟩ :=
    normalized_absent_pair_near_tight a b u v Ctop Dleft hNo₀ hu hv
  rw [hAfull] at hx
  rw [hBfull] at hy
  rw [hAfull,hBfull] at hr
  have hcol : (columnBlock A₀ S).rank = (columnBlock A S).rank := by
    rw [show columnBlock A₀ S = C⁻¹ * columnBlock A S from
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _
      (Matrix.isUnit_nonsing_inv_det C (isUnit_iff_ne_zero.mpr hA))
  have hrow : (rowBlock B₀ T).rank = (rowBlock B T).rank := by
    rw [show rowBlock B₀ T = rowBlock B T * D⁻¹ from
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id]
    exact Matrix.rank_mul_eq_left_of_isUnit_det _ _
      (Matrix.isUnit_nonsing_inv_det D (isUnit_iff_ne_zero.mpr hB))
  rw [hcol] at hx hr
  rw [hrow] at hy hr
  exact ⟨S,T,hunion,hinter,hx,hy,hr⟩

#print axioms raw_absent_pair_near_tight

end SafeSerialFour
