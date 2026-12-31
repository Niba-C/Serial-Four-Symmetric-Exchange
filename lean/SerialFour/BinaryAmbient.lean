import SerialFour.BinarySharpness
import SerialFour.BasisPrefix

/-! Literal ambient completion of the already known binary rectangular
counterexample. The original 4×8 and 8×4 factors are from the cited Mira
example, not newly claimed. This module adds a checked 8×8 realization of
those exact factors, then lifts it to any characteristic-two field. -/

open Matrix
namespace SerialFour.BinarySharpness
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The first four columns of S₂ are B₂; the other four columns are an
explicit basis of the kernel of A₂. T₂ below is its inverse, with A₂ in
the first four rows. -/
def S₂ : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1,0,0,0,1,1,0,1;
     0,0,1,0,1,1,1,0;
     0,0,0,1,1,0,0,0;
     0,1,1,1,0,1,0,0;
     1,0,1,1,0,1,0,0;
     1,1,0,0,0,1,0,0;
     1,1,0,0,0,0,1,0;
     0,1,1,1,0,0,0,1]

def T₂ : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0,1,1,1,0,0,1,0;
     0,1,1,0,1,0,1,0;
     1,0,1,0,0,1,0,1;
     1,1,0,0,0,0,1,1;
     1,1,1,0,0,0,1,1;
     0,0,0,1,1,1,0,0;
     0,0,0,1,1,0,1,0;
     0,0,0,0,1,1,0,1]

def firstFour : Fin 4↪Fin 8 := Fin.castLEEmb (by decide)

theorem binary_completion_left : S₂*T₂=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem binary_completion_right : T₂*S₂=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem binary_completion_A : T₂.submatrix firstFour id=A₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem binary_completion_B : S₂.submatrix id firstFour=B₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

section Transfer
variable (K : Type) [Field K] [CharP K 2]

def Tchar2 : Matrix (Fin 8) (Fin 8) K := T₂.map (phi K)
def Schar2 : Matrix (Fin 8) (Fin 8) K := S₂.map (phi K)

theorem char2_completion_left : Schar2 K*Tchar2 K=1 := by
  unfold Schar2 Tchar2
  rw [←Matrix.map_mul,binary_completion_left]
  simp

theorem char2_transition_det : (Tchar2 K).det≠0 :=
  Matrix.det_ne_zero_of_left_inverse (char2_completion_left K)

theorem char2_transition_inverse : (Tchar2 K)⁻¹=Schar2 K := by
  calc
    _ = 1*(Tchar2 K)⁻¹ := by rw [Matrix.one_mul]
    _ = (Schar2 K*Tchar2 K)*(Tchar2 K)⁻¹ := by rw [char2_completion_left K]
    _ = _ := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (char2_transition_det K)),
        Matrix.mul_one]

theorem char2_transition_A : transitionA (Tchar2 K) firstFour=Achar2 K := by
  ext i j
  change phi K (T₂ (firstFour i) j)=phi K (A₂ i j)
  exact congrArg (phi K) (congrArg (fun M : Matrix (Fin 4) (Fin 8) (ZMod 2)=>M i j)
    binary_completion_A)

theorem char2_transition_B : transitionB (Tchar2 K) firstFour=Bchar2 K := by
  unfold transitionB
  rw [char2_transition_inverse K]
  ext i j
  change phi K (S₂ i (firstFour j))=phi K (B₂ i j)
  exact congrArg (phi K) (congrArg (fun M : Matrix (Fin 8) (Fin 4) (ZMod 2)=>M i j)
    binary_completion_B)

/-- An explicit rank-eight ambient transition matrix witnesses failure of
the literal prescribed-four symmetric exchange in every characteristic-2
field, not merely a rectangular identity frame. -/
theorem char2_ambient_no_serial : ¬ ActualSerial4 (Tchar2 K) firstFour := by
  intro h
  have hh := (actualSerial4_iff (Tchar2 K) (char2_transition_det K) firstFour).mp h
  rw [char2_transition_A K,char2_transition_B K] at hh
  exact char2_no_serial K hh

theorem char2_ambient_counterexample :
    ∃ (T : Matrix (Fin 8) (Fin 8) K) (x : Fin 4↪Fin 8),
      T.det≠0∧¬ActualSerial4 T x :=
  ⟨Tchar2 K,firstFour,char2_transition_det K,char2_ambient_no_serial K⟩

end Transfer
end
end SerialFour.BinarySharpness

#print axioms SerialFour.BinarySharpness.binary_completion_left
#print axioms SerialFour.BinarySharpness.char2_transition_A
#print axioms SerialFour.BinarySharpness.char2_transition_B
#print axioms SerialFour.BinarySharpness.char2_ambient_counterexample
