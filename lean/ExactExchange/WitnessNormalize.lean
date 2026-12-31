import ExactExchange.ExchangeCore
import ExactExchange.NormalizedGap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Matrix

namespace MatroidGap

variable {I F G K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]

/-- A fixed actual witness of a simultaneous exchange. -/
structure WitnessChart (A : Matrix I (F ⊕ G) K) (B : Matrix (F ⊕ G) I K) where
  Fs : Finset F
  Gs : Finset G
  target : (↥Fs ⊕ ↥Gs) ↪ I
  ha : (A.submatrix target (donorEmbedding Fs Gs)).det ≠ 0
  hb : (B.submatrix (donorEmbedding Fs Gs) target).det ≠ 0

namespace WitnessChart

variable {A : Matrix I (F ⊕ G) K} {B : Matrix (F ⊕ G) I K}

abbrev W (c : WitnessChart A B) := ↥c.Fs ⊕ ↥c.Gs
abbrev R (c : WitnessChart A B) := ↥c.Gs
abbrev N (c : WitnessChart A B) := {g : G // g ∉ c.Gs}
abbrev E (c : WitnessChart A B) := c.W ⊕ {f : F // f ∉ c.Fs}

noncomputable section

def a0 (c : WitnessChart A B) : Matrix c.W c.W K :=
  A.submatrix c.target (donorEmbedding c.Fs c.Gs)

def b0 (c : WitnessChart A B) : Matrix c.W c.W K :=
  B.submatrix (donorEmbedding c.Fs c.Gs) c.target

def a (c : WitnessChart A B) : Matrix c.W (F ⊕ G) K :=
  c.a0⁻¹ * A.submatrix c.target id

def b (c : WitnessChart A B) : Matrix (F ⊕ G) c.W K :=
  B.submatrix id c.target * c.b0⁻¹

theorem a0_unit (c : WitnessChart A B) : IsUnit c.a0.det :=
  isUnit_iff_ne_zero.mpr c.ha

theorem b0_unit (c : WitnessChart A B) : IsUnit c.b0.det :=
  isUnit_iff_ne_zero.mpr c.hb

theorem a_wit (c : WitnessChart A B) (i j : c.W) :
    c.a i (donorEmbedding c.Fs c.Gs j) = if i = j then 1 else 0 := by
  have h : c.a.submatrix id (donorEmbedding c.Fs c.Gs) = c.a0⁻¹ * c.a0 := by
    ext i j
    simp [a,a0, Matrix.mul_apply]
  rw [Matrix.nonsing_inv_mul _ c.a0_unit] at h
  simpa [Matrix.one_apply] using congrArg (fun M : Matrix c.W c.W K => M i j) h

theorem b_wit (c : WitnessChart A B) (i j : c.W) :
    c.b (donorEmbedding c.Fs c.Gs i) j = if i = j then 1 else 0 := by
  have h : c.b.submatrix (donorEmbedding c.Fs c.Gs) id = c.b0 * c.b0⁻¹ := by
    ext i j
    simp [b,b0, Matrix.mul_apply]
  rw [Matrix.mul_nonsing_inv _ c.b0_unit] at h
  simpa [Matrix.one_apply] using congrArg (fun M : Matrix c.W c.W K => M i j) h

theorem restricted_identity (c : WitnessChart A B) (hAB : A * B = 1) :
    A.submatrix c.target id * B.submatrix id c.target = (1 : Matrix c.W c.W K) := by
  ext i j
  have h := congrArg (fun M : Matrix I I K => M (c.target i) (c.target j)) hAB
  change (A*B) (c.target i) (c.target j) = (1:Matrix I I K) (c.target i) (c.target j) at h
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id_eq] at h ⊢
  simpa [c.target.injective.eq_iff] using h

theorem normalized_product (c : WitnessChart A B) (hAB : A * B = 1) :
    c.a * c.b = c.a0⁻¹ * c.b0⁻¹ := by
  calc
    c.a*c.b = c.a0⁻¹ * (A.submatrix c.target id * B.submatrix id c.target) * c.b0⁻¹ := by
      simp [a,b,Matrix.mul_assoc]
    _ = _ := by rw [c.restricted_identity hAB, Matrix.mul_one]

/-- Remaining good donors, with the witness good donors represented by the
literal normalized identity columns and rows in fullA/fullB. -/
def Ag (c : WitnessChart A B) : Matrix c.R c.N K :=
  Matrix.of fun i g => c.a (Sum.inr i) (Sum.inr g.val)

def Bg (c : WitnessChart A B) : Matrix c.N c.R K :=
  Matrix.of fun g j => c.b (Sum.inr g.val) (Sum.inr j)

/-- Artificial identity axes and remaining bad donors, with a minus sign
on the bad-donor column (the sign is algebraic, not an extra donor). -/
def U (c : WitnessChart A B) : Matrix c.R c.E K :=
  Matrix.of fun i e => match e with
    | Sum.inl j => c.a0⁻¹ (Sum.inr i) j
    | Sum.inr f => - c.a (Sum.inr i) (Sum.inl f.val)

def V (c : WitnessChart A B) : Matrix c.E c.R K :=
  Matrix.of fun e j => match e with
    | Sum.inl i => c.b0⁻¹ i (Sum.inr j)
    | Sum.inr f => c.b (Sum.inl f.val) (Sum.inr j)

private theorem sum_partition {D : Type*} [Fintype D] [DecidableEq D]
    (s : Finset D) (f : D → K) :
    (∑ x : D, f x) =
      (∑ x : ↥s, f x.val) + (∑ x : {x : D // x ∉ s}, f x.val) := by
  classical
  let e : (↥s ⊕ {x : D // x ∉ s}) ≃ D := Equiv.sumCompl (fun x => x ∈ s)
  calc
    (∑ x : D, f x) = ∑ x : ↥s ⊕ {x : D // x ∉ s}, f (e x) := by
      exact (Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm
    _ = _ := by simp [Fintype.sum_sum_type,e]

theorem normalized_relation (c : WitnessChart A B) (hAB : A * B = 1) :
    (1 : Matrix c.R c.R K) + c.Ag * c.Bg = c.U * c.V := by
  classical
  ext i j
  have h := congrArg (fun M : Matrix c.W c.W K => M (Sum.inr i) (Sum.inr j))
    (c.normalized_product hAB)
  change (c.a*c.b) (Sum.inr i) (Sum.inr j) =
    (c.a0⁻¹*c.b0⁻¹) (Sum.inr i) (Sum.inr j) at h
  simp only [Matrix.mul_apply] at h
  rw [Fintype.sum_sum_type,
    sum_partition c.Fs (fun f => c.a (Sum.inr i) (Sum.inl f) * c.b (Sum.inl f) (Sum.inr j)),
    sum_partition c.Gs (fun g => c.a (Sum.inr i) (Sum.inr g) * c.b (Sum.inr g) (Sum.inr j))] at h
  have hf : (∑ f : ↥c.Fs, c.a (Sum.inr i) (Sum.inl f.val) *
      c.b (Sum.inl f.val) (Sum.inr j)) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    have hh := c.a_wit (Sum.inr i) (Sum.inl f)
    simp at hh
    rw [hh,zero_mul]
  have hg : (∑ g : ↥c.Gs, c.a (Sum.inr i) (Sum.inr g.val) *
      c.b (Sum.inr g.val) (Sum.inr j)) = (1:Matrix c.R c.R K) i j := by
    calc
      _ = ∑ g : ↥c.Gs, (1:Matrix c.R c.R K) i g * (1:Matrix c.R c.R K) g j := by
        apply Finset.sum_congr rfl
        intro g _
        have ha := c.a_wit (Sum.inr i) (Sum.inr g)
        have hb := c.b_wit (Sum.inr g) (Sum.inr j)
        simp [Matrix.one_apply] at ha hb ⊢
        rw [ha,hb]
        by_cases hgj : g = j <;> simp [hgj]
      _ = _ := by rw [← Matrix.mul_apply, Matrix.one_mul]
  rw [hf,hg,zero_add] at h
  change (1:Matrix c.R c.R K) i j + (c.Ag*c.Bg) i j = (c.U*c.V) i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Ag, Bg, U, V, Matrix.of_apply,
    neg_mul, Finset.sum_neg_distrib]
  rw [Fintype.sum_sum_type] at h
  linear_combination h

end
end WitnessChart

#print axioms WitnessChart.a_wit
#print axioms WitnessChart.b_wit
#print axioms WitnessChart.normalized_relation

end MatroidGap
