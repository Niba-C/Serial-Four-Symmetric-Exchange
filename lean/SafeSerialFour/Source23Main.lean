import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Cycles
import SafeSerialFour.ActualClassification
import SafeSerialFour.NoPure

open Matrix
namespace SafeSerialFour.Source23

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- A traced label in a minimum failure has at least two nonzero column
entries. A pure active factor would yield a literal serial-four chain
via the verified rank-three pivot theorem. -/
theorem minimum_traced_two_A [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∀ d, (B*A) d d ≠ 0 → ∃ i j : Fin 4, i ≠ j ∧ A i d ≠ 0 ∧ A j d ≠ 0 := by
  intro d ht
  obtain ⟨i,ha,hb⟩ := nonzero_trace_isActive A B ht
  obtain ⟨j,hji,hj⟩ := (minimum_no_pure_active A B hMin ha hb).1
  exact ⟨i,j,Ne.symm hji,ha,hj⟩

theorem minimum_traced_no_denseB [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0 :=
  fun d ht => (minimum_nonzero_trace_no_dense A B hMin d ht).2

/-- Full repaired V4 source A2/B3 exclusion, in the exact normalized
coordinates. All Gram pair restrictions, nonzero-trace sparse support,
bilaterality and serial-prefix consequences are discharged by actual
minimum-failure theorems. Only the source hypothesis and its support
shape remain, as intended for this intermediate classification. -/
theorem minimum_shape23_not_source [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False := by
  have hNo := minimum_noFlag A B hMin
  have hNN := minimum_trace_pair_zero A B hMin
  have hReach := reachAtMostOneA_of_noFlag A B hMin.1 hNo
  have hNoPureA := minimum_traced_two_A A B hMin
  have hNoDenseB := minimum_traced_no_denseB A B hMin
  have hPair := minimum_zero_trace_active_all_pair_zero A B hMin g
    (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hBilateral := (minimum_bilateral A B hMin).1
  obtain ⟨q,hq⟩ := reconstruct_shape_exists A B h hMin.1 hPair hSource
  have hAbsent := reconstruct_not_viable A B h hq hMin.1 hNo hPair hSource hNN hNoDenseB
  have hcross := reconstruct_absent_cross A B h hq hMin.1 hPair hAbsent
  obtain ⟨p,hpR,⟨E⟩⟩ := exists_viable_R A B h hMin.1 hNN
  obtain ⟨hp0,hp1,hp2,hp3,hBp3⟩ := viable_R_pure A B h hMin.1 hNo hPair hSource
    hNN hNoDenseB hBilateral hpR E
  have hp : PureR A B p := ⟨hp0,hp1,hp2,hp3,hBp3,hpR⟩
  have hconstraints := L_serial_constraints A B h hMin.1 hNo hPair hp
  have hqu : u A q ≠ 0 := by unfold u; rw [hq.a2]; exact neg_ne_zero.mpr hq.a0
  exact serial_trace_contradiction A B hMin hReach h hPair hSource hNN hNoDenseB
    hNoPureA hconstraints q hqu hcross

/-- The literal unnormalized A2/B3 source exclusion: two active rows,
one B-only row, and one completely missing row, in any original order.
This is the actual formerly omitted orientation, not a transpose of the
other source theorem. -/
theorem minimum_O23_not_source [SafeCharFour K] (hMin : MinimumFailure A B)
    (g : J) (r s k l : Fin 4)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hrA : A r g ≠ 0) (hsA : A s g ≠ 0) (hkA : A k g = 0) (hlA : A l g = 0)
    (hrB : B g r ≠ 0) (hsB : B g s ≠ 0) (hkB : B g k ≠ 0) (hlB : B g l = 0)
    (hTrace : (B*A) g g = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0) : False := by
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
  let γ := A r g * B g r
  have hγ : γ ≠ 0 := mul_ne_zero hrA hrB
  let w : Fin 4 → K := ![(A r g)⁻¹,(A s g)⁻¹,B g k / γ,1]
  have hw : ∀ i, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp [w,hrA,hsA,hkB,hγ]
  let A' := chartA A e w
  let B' := chartB B e w
  have hAB' : A'*B'=1 := chart_identity A B hMin.1 e w hw
  have hGram : B'*A'=B*A := chart_gram A B e w hw
  have hMin' : MinimumFailure A' B' := by
    refine ⟨hAB',?_,hMin.2.2⟩
    intro hFlag
    apply minimum_noFlag A B hMin
    exact chartFlag_lifts A B e w ((serialFlag_iff_serial4 A' B').mpr hFlag)
  have ha0 : A' 0 g = 1 := by simp [A',w,he0,hrA]
  have ha1 : A' 1 g = 1 := by simp [A',w,he1,hsA]
  have ha2 : A' 2 g = 0 := by simp [A',w,he2,hkA]
  have ha3 : A' 3 g = 0 := by simp [A',w,he3,hlA]
  have hb0 : B' g 0 = γ := by simp [B',w,he0,γ,mul_comm]
  have hb2 : B' g 2 = γ := by
    simp only [B',chartB_apply,he2]
    change B g k * (B g k / γ)⁻¹ = γ
    field_simp [hkB,hγ]
  have hb3 : B' g 3 = 0 := by simp [B',w,he3,hlB]
  have ht : (B'*A') g g = 0 := by rw [hGram,hTrace]
  have hb1 : B' g 1 = -γ := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,ha0,ha1,ha2,ha3,hb0] at ht
    simp at ht
    linear_combination ht
  have hshape : Shape A' B' g γ := ⟨hγ,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3⟩
  have hSource' : ∀ d, (∃ i, A' i d * B' d i ≠ 0) → (B'*A') d g = 0 := by
    intro d hd
    obtain ⟨i,hi⟩ := hd
    rw [hGram]
    exact hSource d ⟨e i,(chart_active_at_iff A B e w hw i d).mp hi⟩
  exact minimum_shape23_not_source A' B' hMin' hshape hSource'

#print axioms minimum_traced_two_A
#print axioms minimum_traced_no_denseB
#print axioms minimum_shape23_not_source
#print axioms minimum_O23_not_source

end SafeSerialFour.Source23
