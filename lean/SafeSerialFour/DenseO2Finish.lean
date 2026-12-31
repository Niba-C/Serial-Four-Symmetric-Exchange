import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Trace

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem minimum_denseO2_shape_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g : J} {δ : K} (H : DenseO2Shape A B g δ) : False := by
  have H' : DenseO2At A B g 0 1 2 3 δ := ⟨by decide,by decide,by decide,by decide,by decide,
    by decide,H.gamma_ne,H.col,H.row0,H.row1,H.row2,H.row3⟩
  obtain ⟨h,p,hT⟩ := H.exists_principal_three hMin
  have hContr (h p : J) (hgh : (B*A) g h≠0) (hhp : (B*A) h p≠0) (hpg : (B*A) p g≠0) : False := by
    rcases H'.cycle_pattern hMin hgh hhp hpg with P|P|P|P
    · exact H'.both_cycles_impossible hMin (H'.both_of_pattern hMin P)
    · exact H'.swapKL.both_cycles_impossible hMin (H'.swapKL.both_of_pattern hMin P)
    · exact H'.swapRS.both_cycles_impossible hMin (H'.swapRS.both_of_pattern hMin P)
    · exact H'.swapRS.swapKL.both_cycles_impossible hMin (H'.swapRS.swapKL.both_of_pattern hMin P)
  rcases H.triple_cycle_term hMin hT with he|he
  · exact hContr h p he.1 he.2.1 he.2.2
  · exact hContr p h he.1 he.2.1 he.2.2

/-- No active tracezero donor in a minimum failure can have a dense
column factor. The actual scaled coordinate chart preserves all paired
prefix determinants and the AB identity. -/
theorem minimum_O_no_denseA [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (g : J) (ht : (B*A) g g=0) (ha : ∃ i,A i g*B g i≠0) : ∃ i,A i g=0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨r,s,hrs,hr,hs,hAll⟩ := minimum_O_two_active A B hMin g ht ha
  have hOther : ∀ r s : Fin 4,r≠s→∃ k l : Fin 4,k≠r∧k≠s∧l≠r∧l≠s∧k≠l := by decide
  obtain ⟨k,l,hkr,hks,hlr,hls,hkl⟩ := hOther r s hrs
  have hrk : r≠k := Ne.symm hkr
  have hrl : r≠l := Ne.symm hlr
  have hsk : s≠k := Ne.symm hks
  have hsl : s≠l := Ne.symm hls
  have hBk : B g k=0 := by
    by_contra hne
    exact (hAll k (mul_ne_zero (hn k) hne)).elim hkr hks
  have hBl : B g l=0 := by
    by_contra hne
    exact (hAll l (mul_ne_zero (hn l) hne)).elim hlr hls
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four r s k l hrs hrk hrl hsk hsl hkl
  let w : Fin 4→K := fun i=>(A (e i) g)⁻¹
  have hw : ∀ i,w i≠0 := fun i=>inv_ne_zero (hn (e i))
  let A' := chartA A e w
  let B' := chartB B e w
  have hGram : B'*A'=B*A := chart_gram A B e w hw
  have hMin' : MinimumFailure A' B' := by
    refine ⟨chart_identity A B hMin.1 e w hw,?_,hMin.2.2⟩
    intro hf
    exact minimum_noFlag A B hMin (chartFlag_lifts A B e w ((serialFlag_iff_serial4 A' B').mpr hf))
  let δ := A r g*B g r
  have hCol (i : Fin 4) : A' i g=1 := by simp [A',w,hn]
  have hb0 : B' g 0=δ := by simp [B',w,δ,e0,mul_comm]
  have hb2 : B' g 2=0 := by simp [B',w,e2,hBk]
  have hb3 : B' g 3=0 := by simp [B',w,e3,hBl]
  have hb1 : B' g 1= -δ := by
    have he : (B'*A') g g=0 := by rw [hGram,ht]
    rw [Matrix.mul_apply,Fin.sum_univ_four] at he
    simp [hCol,hb0,hb2,hb3] at he
    linear_combination he
  exact minimum_denseO2_shape_impossible A' B' hMin' ⟨hr,hCol,hb0,hb1,hb2,hb3⟩

/-- Actual O support bound: both factors have a zero coordinate. -/
theorem minimum_O_no_dense [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (g : J) (ht : (B*A) g g=0) (ha : ∃ i,A i g*B g i≠0) :
    (∃ i,A i g=0)∧(∃ i,B g i=0) := by
  refine ⟨minimum_O_no_denseA A B hMin g ht ha,?_⟩
  obtain ⟨i,hi⟩ := ha
  have ht' : (A.transpose*B.transpose) g g=0 := by rw [←Matrix.transpose_mul]; exact ht
  have hi' : B.transpose i g*A.transpose g i≠0 := by
    simpa [Matrix.transpose_apply,mul_comm] using hi
  exact minimum_O_no_denseA B.transpose A.transpose (minimum_transpose A B hMin) g ht' ⟨i,hi'⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_denseO2_shape_impossible
#print axioms SafeSerialFour.minimum_O_no_dense
