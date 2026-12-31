import SerialFour.CharThreeTranspose
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.OMissingChart

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def MissingDonor (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (k : Fin 4) : Prop :=
  A k g=0 ∧ B g k=0 ∧ (∀ i≠k,A i g*B g i≠0)

theorem missing_no_coactive [CharP K 3] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (hNo : ¬SerialFlag A B) {g h : J} {k : Fin 4}
    (hM : MissingDonor A B g k) (hh : A k h*B h k≠0) : ¬PairViable A B g h := by
  intro hv
  have hne : g≠h := by intro he; exact hh (by rw [←he,hM.1,zero_mul])
  obtain ⟨E⟩ := pairEndpoint_of_viable hne hv
  exact hh (PairData.missing_row_not_other_active (E.reach_off_pair hNo) hM.1 hM.2.1 hM.2.2)

/-- A viable column meeting the missing coordinate belongs to the span of
the original dense-on-three column and that coordinate vector. -/
theorem missing_viable_column [CharP K 3] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (hAB : A*B=1) (hNo : ¬SerialFlag A B) {g h : J} {k : Fin 4}
    (hM : MissingDonor A B g k) (hV : PairViable A B g h) (hA : A k h≠0) :
    ∃ lam mu : K,∀ i,A i h=lam*A i g+mu*basisVec k i := by
  have hne : g≠h := by intro he; exact hA (by rw [←he,hM.1])
  obtain ⟨E⟩ := pairEndpoint_of_viable hne hV
  have hv : ∃ j : Fin 4, B h j≠0 := by
    by_contra hn
    push_neg at hn
    exact E.row_not_proportional ⟨0,fun i=>by simp [hn]⟩
  have hB : B h k=0 := by
    by_contra hh
    exact missing_no_coactive hNo hM (mul_ne_zero hA hh) hV
  have hMissing : (framePair A B g h).Missing k := ⟨hM.1,hM.2.1,hA,hB,hM.2.2⟩
  have hNR (i j : Fin 4) : ¬(framePair A B g h).Reach i j := by
    intro hr
    exact PairData.missing_no_reach hMissing E.kernel E.complementary_tests
      (E.reach_off_pair hNo) (E.triangular_of_reach hAB hNo hr) i j hr
  let ra : Fin 3→K := fun i=>A (k.succAbove i) h/A (k.succAbove i) g
  let rb : Fin 3→K := fun i=>B h (k.succAbove i)/B g (k.succAbove i)
  have hga : ∀ i : Fin 3,A (k.succAbove i) g≠0 :=
    fun i=>(mul_ne_zero_iff.mp (hM.2.2 _ (k.succAbove_ne i))).1
  have hgb : ∀ i : Fin 3,B g (k.succAbove i)≠0 :=
    fun i=>(mul_ne_zero_iff.mp (hM.2.2 _ (k.succAbove_ne i))).2
  have hrcB : ∃ i j,rb i≠rb j := by
    by_contra hn
    push_neg at hn
    apply E.row_not_proportional
    refine ⟨rb 0,fun i=>?_⟩
    by_cases hi : i=k
    · subst i; simp [hB,hM.2.1]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      calc
        _ = rb j* B g (k.succAbove j) := (div_mul_cancel₀ _ (hgb j)).symm
        _ = _ := by rw [hn j 0]
  have hrcA : ∀ i,ra i=ra 0 := by
    intro i
    by_contra hri
    obtain ⟨u,v,huvA,huvB⟩ := exists_differing_pair ra rb ⟨i,0,hri⟩ hrcB
    let I := k.succAbove u
    let J' := k.succAbove v
    have hma : (framePair A B g h).minorA I J'≠0 := by
      intro he
      apply huvA
      apply (div_eq_div_iff (hga u) (hga v)).mpr
      change A I g*A J' h - A I h*A J' g=0 at he
      linear_combination -he
    have hmb : (framePair A B g h).minorB I J'≠0 := by
      intro he
      apply huvB
      apply (div_eq_div_iff (hgb u) (hgb v)).mpr
      change B g I*B h J' - B g J'*B h I=0 at he
      linear_combination -he
    exact hNR I J' ⟨mul_ne_zero hma hmb,Or.inl (Or.inl (hM.2.2 _ (k.succAbove_ne u)))⟩
  refine ⟨ra 0,A k h,fun i=>?_⟩
  by_cases hi : i=k
  · subst i
    simp [hM.1,basisVec]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [basisVec,if_neg (k.succAbove_ne j),mul_zero,add_zero]
    calc
      _ = ra j*A (k.succAbove j) g := (div_mul_cancel₀ _ (hga j)).symm
      _ = _ := by rw [hrcA j]

theorem pairViable_transpose {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J} :
    PairViable B.transpose A.transpose g h ↔ PairViable A B g h := by
  constructor <;> rintro ⟨f,hA,hB,hg,hh⟩
  · refine ⟨f,?_,?_,hg,hh⟩
    · rw [← Matrix.det_transpose (A.submatrix id f)]
      exact hB
    · rw [← Matrix.det_transpose (B.submatrix f id)]
      exact hA
  · refine ⟨f,?_,?_,hg,hh⟩
    · change (B.submatrix f id).transpose.det≠0
      rwa [Matrix.det_transpose]
    · change (A.submatrix id f).transpose.det≠0
      rwa [Matrix.det_transpose]

end
end SerialFour

#print axioms SerialFour.missing_no_coactive
#print axioms SerialFour.missing_viable_column
