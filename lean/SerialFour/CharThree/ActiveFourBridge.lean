import SerialFour.CharThree.ActiveFour
import SerialFour.CharThree.ActiveFourSupport
import SerialFour.CharThree.ActiveFourMatching
import SerialFour.CharThreeTracedMain
import SerialFour.DenseO2Finish
import SerialFour.FinalPartner

open Matrix
open SerialFour.ActiveFourPrefix SerialFour.ActiveFourMasks SerialFour.ActiveFourCert
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- Actual four-active principal determinant exclusion, with the recovered
char3 singleton-active and O22 non-dense classifications. The finite
mask certificate is reused unchanged, and every support count is derived
from the actual matrix entries. -/
theorem minimum_active_four_det_zero
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0)
    (f : Fin 4↪J) (hActive : ∀ i,IsActive A B (f i)) :
    ((B*A).submatrix f f).det=0 := by
  have hNo := minimum_noFlag A B hMin
  have hPair : ∀ g h,IsActive A B g→IsActive A B h→pairTerm (B*A) g h=0 :=
    fun g h hg hh => senior_pair_zero_of_noFlag A B hMin.1 hNo hg hh
  have hNp : ∀ (g : J) (i : Fin 4), A i g≠0→B g i≠0→
      (∃ j,j≠i∧A j g≠0)∧(∃ j,j≠i∧B g j≠0) :=
    fun g i ha hb=>minimum_no_pure_active A B hMin ha hb
  have hN : ∀ g : J,(B*A) g g≠0→
      ∃ r : Fin 4,A r g*B g r≠0∧∀ k,A k g*B g k≠0→k=r :=
    minimum_nonzero_trace_singleton_charThree A B hMin
  have hO : ∀ g : J,(B*A) g g=0→IsActive A B g→
      ∃ r s : Fin 4,r≠s∧A r g*B g r≠0∧A s g*B g s≠0∧
        (∀ k,A k g*B g k≠0→k=r∨k=s)∧
        (∃ i,A i g=0)∧(∃ i,B g i=0) := by
    intro g ht hg
    obtain ⟨i,ha,hb⟩ := hg
    have hact : ∃ r : Fin 4,A r g*B g r≠0 := ⟨i,mul_ne_zero ha hb⟩
    obtain ⟨r,s,hrs,hr,hs,hall⟩ := minimum_O_two_active A B hMin g ht hact
    obtain ⟨ha0,hb0⟩ := minimum_O_no_dense A B hMin g ht hact
    exact ⟨r,s,hrs,hr,hs,hall,ha0,hb0⟩
  refine CharThree.active_four_det_zero_of_conditions A B hPair ?_ hTriple f hActive
  intro e ha hb n ht he
  refine CharThree.endpoint_conditions_of_support_matching A B e ha hb n ht he
    (CharThree.support_counts_from_N1_O A B hNp hN hO) ?_
  exact CharThree.endpoint_matching_of_local A B e ha hb
    (fun i j ai bi=>no_localReach_of_endpoint A B hNo e ha hb i j ai bi)
    (fun C D hc hd hNo' hAct=>by
      obtain ⟨p,hdiag,hoff,_⟩ := local_perfect_matching C D hc hd hNo' hAct
      exact ⟨p,hdiag,hoff⟩)

#print axioms minimum_active_four_det_zero
end
end SerialFour
