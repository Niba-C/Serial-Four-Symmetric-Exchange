import SerialFour.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Sharpness only: the literal known binary counterexample of Mira,
    `manuscripts/prescribed-four.md`, commit e0f9cb2,
    blob 5b097b477c5f350a24f7fdeec00a822f7fa5eb47.
    No novelty claim for these matrices or their obstruction.
    Complete article URL:
    https://github.com/Mira-Cult/math/blob/e0f9cb2/notes/combinatorics/serial-symmetric-exchange/manuscripts/prescribed-four.md

    This module independently certifies the original example and then maps
    it to any field of characteristic 2. No dependency on the new ordinary
    characteristic-3 work, and no native_decide.
-/

open Matrix
namespace SerialFour.BinarySharpness

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Columns in the original order L=0,1,2, R=3,4,5, W=6,7. -/
def A₂ : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![0,1,1,1,0,0,1,0;
     0,1,1,0,1,0,1,0;
     1,0,1,0,0,1,0,1;
     1,1,0,0,0,0,1,1]

/-- The transpose of the source's V, in exactly the same label order. -/
def B₂ : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  !![1,0,0,0;
     0,0,1,0;
     0,0,0,1;
     0,1,1,1;
     1,0,1,1;
     1,1,0,0;
     1,1,0,0;
     0,1,1,1]

private theorem ab_entries :
    ∀ i j : Fin 4, (A₂ * B₂) i j = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem binary_ab : A₂ * B₂ = 1 := by
  ext i j
  exact ab_entries i j

private theorem first_slot :
    ∀ (i : Fin 4) (j : Fin 8), A₂ i j ≠ 0 → B₂ j i ≠ 0 → j = 6 ∨ j = 7 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Determinant polynomial with explicit constant-size evaluation. -/
def detEval {F : Type*} [CommRing F] (M : Matrix (Fin 4) (Fin 4) F) : F :=
    M 0 0*(M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
      M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1)-
    M 0 1*(M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
      M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0)+
    M 0 2*(M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
      M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0)-
    M 0 3*(M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
      M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0)

theorem detEval_correct {F : Type*} [CommRing F] (M : Matrix (Fin 4) (Fin 4) F) :
    M.det = detEval M := by
  unfold detEval
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-(1:F)) ^ 0 * M 0 0 * _ + (-1:F)^1*M 0 1*_+
    (-1:F)^2*M 0 2*_+(-1:F)^3*M 0 3*_ = _
  have h12 : (1:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h21 : (2:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h22 : (2:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h31 : (3:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h32 : (3:Fin 4).succAbove (2:Fin 3)=2 := by decide
  norm_num [h12,h21,h22,h31,h32]
  <;> ring

def cols (a b c d : Fin 8) : Fin 4 → Fin 8 := ![a,b,c,d]

/-- A static, stronger-than-needed obstruction to any final endpoint
    containing the first donor in W. Repeated labels included harmlessly. -/
def bad (g h p q : Fin 8) : Prop :=
    detEval (A₂.submatrix id (cols g h p q)) = 0 ∨
    detEval (B₂.submatrix (cols g h p q) id) = 0

instance (g h p q : Fin 8) : Decidable (bad g h p q) := by
  unfold bad
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk60 : ∀ p q : Fin 8, bad 6 0 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk61 : ∀ p q : Fin 8, bad 6 1 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk62 : ∀ p q : Fin 8, bad 6 2 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk63 : ∀ p q : Fin 8, bad 6 3 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk64 : ∀ p q : Fin 8, bad 6 4 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk65 : ∀ p q : Fin 8, bad 6 5 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk66 : ∀ p q : Fin 8, bad 6 6 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk67 : ∀ p q : Fin 8, bad 6 7 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk70 : ∀ p q : Fin 8, bad 7 0 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk71 : ∀ p q : Fin 8, bad 7 1 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk72 : ∀ p q : Fin 8, bad 7 2 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk73 : ∀ p q : Fin 8, bad 7 3 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk74 : ∀ p q : Fin 8, bad 7 4 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk75 : ∀ p q : Fin 8, bad 7 5 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk76 : ∀ p q : Fin 8, bad 7 6 p q := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk77 : ∀ p q : Fin 8, bad 7 7 p q := by decide

private theorem chunk6 (h p q : Fin 8) : bad 6 h p q := by
  fin_cases h
  · exact chunk60 p q
  · exact chunk61 p q
  · exact chunk62 p q
  · exact chunk63 p q
  · exact chunk64 p q
  · exact chunk65 p q
  · exact chunk66 p q
  · exact chunk67 p q

private theorem chunk7 (h p q : Fin 8) : bad 7 h p q := by
  fin_cases h
  · exact chunk70 p q
  · exact chunk71 p q
  · exact chunk72 p q
  · exact chunk73 p q
  · exact chunk74 p q
  · exact chunk75 p q
  · exact chunk76 p q
  · exact chunk77 p q

theorem final_missing_W (d : Fin 4 → Fin 8)
    (hW : d 0 = 6 ∨ d 0 = 7) :
    (A₂.submatrix id d).det = 0 ∨ (B₂.submatrix d id).det = 0 := by
  have hd : d = cols (d 0) (d 1) (d 2) (d 3) := by
    funext i
    fin_cases i <;> rfl
  have hh : bad (d 0) (d 1) (d 2) (d 3) := by
    rcases hW with h6 | h7
    · simpa only [h6] using chunk6 (d 1) (d 2) (d 3)
    · simpa only [h7] using chunk7 (d 1) (d 2) (d 3)
  unfold bad at hh
  rw [←detEval_correct, ←detEval_correct, ←hd] at hh
  exact hh

/-- No actual binary serial flag; the obstruction uses the singleton and
    full prefixes, so it implies failure of the entire nested chain. -/
theorem binary_no_serial : ¬ SerialFour.SerialFlag A₂ B₂ := by
  rintro ⟨r,d,h⟩
  have h1 := h 1 (by decide)
  have ha : A₂ (r 0) (d 0) ≠ 0 := by
    simpa [Matrix.det_fin_one, Matrix.submatrix_apply, SerialFour.takeEmbedding_apply] using h1.1
  have hb : B₂ (d 0) (r 0) ≠ 0 := by
    simpa [Matrix.det_fin_one, Matrix.submatrix_apply, SerialFour.takeEmbedding_apply] using h1.2
  have hW := first_slot (r 0) (d 0) ha hb
  have h4 := h 4 (by decide)
  have hr : SerialFour.takeEmbedding r.toEmbedding 4 (by decide) = r.toEmbedding := by
    ext i
    simp [SerialFour.takeEmbedding_apply]
  have hd : SerialFour.takeEmbedding d 4 (by decide) = d := by
    ext i
    simp [SerialFour.takeEmbedding_apply]
  rw [hr,hd] at h4
  rcases final_missing_W d hW with hz | hz
  · have he : (A₂.submatrix r d) = (A₂.submatrix id d).submatrix r id := rfl
    apply h4.1
    change (A₂.submatrix r d).det=0
    rw [he, Matrix.det_permute, hz, mul_zero]
  · have he : (B₂.submatrix d r) = (B₂.submatrix d id).submatrix id r := rfl
    apply h4.2
    change (B₂.submatrix d r).det=0
    rw [he, Matrix.det_permute', hz, mul_zero]

section Transfer
variable (K : Type*) [Field K] [CharP K 2]

/-- The canonical prime-field homomorphism into any characteristic-two field. -/
def phi : ZMod 2 →+* K := ZMod.castHom (dvd_refl (2 : ℕ)) K

def Achar2 : Matrix (Fin 4) (Fin 8) K := A₂.map (phi K)
def Bchar2 : Matrix (Fin 8) (Fin 4) K := B₂.map (phi K)

theorem char2_ab : Achar2 K * Bchar2 K = 1 := by
  unfold Achar2 Bchar2
  rw [← Matrix.map_mul, binary_ab]
  simp

theorem char2_no_serial : ¬ SerialFour.SerialFlag (Achar2 K) (Bchar2 K) := by
  intro h
  apply binary_no_serial
  rcases h with ⟨r,d,h⟩
  refine ⟨r,d,?_⟩
  intro k hk
  have hh := h k hk
  constructor
  · intro hz
    apply hh.1
    unfold Achar2
    rw [← (phi K).map_det_submatrix, hz, map_zero]
  · intro hz
    apply hh.2
    unfold Bchar2
    rw [← (phi K).map_det_submatrix, hz, map_zero]

/-- Sharpness for the literal rectangular theorem, in each field of
    characteristic two. The standard represented-basis reduction gives
    the actual prescribed-four matroid counterexample. -/
theorem char2_counterexample :
    ∃ (A : Matrix (Fin 4) (Fin 8) K) (B : Matrix (Fin 8) (Fin 4) K),
      A * B = 1 ∧ ¬ SerialFour.SerialFlag A B :=
  ⟨Achar2 K, Bchar2 K, char2_ab K, char2_no_serial K⟩

end Transfer
end SerialFour.BinarySharpness

#print axioms SerialFour.BinarySharpness.binary_ab
#print axioms SerialFour.BinarySharpness.binary_no_serial
#print axioms SerialFour.BinarySharpness.char2_counterexample
