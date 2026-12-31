import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Finish

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem minimum_O33_not_source [CharP K 3]
    (hMin : MinimumFailure A B)
    (g : J) (r s k l : Fin 4)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hrA : A r g ≠ 0) (hsA : A s g ≠ 0) (hkA : A k g ≠ 0) (hlA : A l g = 0)
    (hrB : B g r ≠ 0) (hsB : B g s ≠ 0) (hkB : B g k = 0) (hlB : B g l ≠ 0)
    (hTrace : (B*A) g g = 0)
    (hSource : ∀ d, (∃ i,A i d*B d i≠0) → (B*A) d g=0) : False := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
  let γ := A r g * B g r
  have hγ : γ ≠ 0 := mul_ne_zero hrA hrB
  let w : Fin 4 → K := ![(A r g)⁻¹,(A s g)⁻¹,(A k g)⁻¹,B g l/γ]
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp [w,hrA,hsA,hkA,hlB,hγ]
  let A' := chartA A e w
  let B' := chartB B e w
  have hAB' : A'*B'=1 := chart_identity A B hMin.1 e w hw
  have hGram : B'*A'=B*A := chart_gram A B e w hw
  have hMin' : MinimumFailure A' B' := by
    refine ⟨hAB',?_,hMin.2.2⟩
    intro hFlag
    apply minimum_noFlag A B hMin
    exact chartFlag_lifts A B e w ((serialFlag_iff_serial4 A' B').mpr hFlag)
  have ha0 : A' 0 g=1 := by simp [A',w,he0,hrA]
  have ha1 : A' 1 g=1 := by simp [A',w,he1,hsA]
  have ha2 : A' 2 g=1 := by simp [A',w,he2,hkA]
  have ha3 : A' 3 g=0 := by simp [A',w,he3,hlA]
  have hb0 : B' g 0=γ := by simp [B',w,he0,γ,mul_comm]
  have hb2 : B' g 2=0 := by simp [B',w,he2,hkB]
  have hb3 : B' g 3=γ := by
    simp only [B',chartB_apply,he3]
    change B g l * (B g l/γ)⁻¹ = γ
    field_simp [hlB,hγ]
  have ht : (B'*A') g g=0 := by rw [hGram,hTrace]
  have hb1 : B' g 1=-γ := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,ha0,ha1,ha2,ha3,hb0,hb2,hb3] at ht
    simp at ht
    linear_combination ht
  have hshape : Shape A' B' g γ := ⟨hγ,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3⟩
  have hSource' : ∀ d, (∃ i,A' i d*B' d i≠0) → (B'*A') d g=0 := by
    intro d hd
    obtain ⟨i,hi⟩ := hd
    rw [hGram]
    exact hSource d ⟨e i,(chart_active_at_iff A B e w hw i d).mp hi⟩
  exact minimum_shape33_not_source A' B' hMin' hshape hSource'


#print axioms minimum_O33_not_source
end SerialFour.Source33
