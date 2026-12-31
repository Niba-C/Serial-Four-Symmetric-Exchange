import SerialFour.ActiveLayers
import SerialFour.FinalDispatch
import SerialFour.DoublePlaneFinish
import SerialFour.CharThree.SingletonSenior
import SerialFour.CharThree.PairSum
import SerialFour.DoubleDoubleMain
import SerialFour.DoubleSingleMain
import SerialFour.CharThreeTracedMain

open scoped Matrix
namespace SerialFour
noncomputable section
variable {J K : Type} [Fintype J] [DecidableEq J] [Field K] [CharP K 3]

/-- No actual minimum-size exceptional frame in any field of
characteristic three: all active layers and all rank-plane alternatives
are discharged by the independently recovered char3 proof modules. -/
theorem minimum_failure_impossible_charThree
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : False := by
  have hN1 : FinalRanks.N1Frame A B :=
    FinalRanks.minimum_N1_of_no_O A B (minimum_no_O A B hMin)
      (minimum_nonzero_trace_singleton_charThree A B hMin)
  have hPartner (C : Matrix (Fin 4) J K) (D : Matrix J (Fin 4) K)
      (hM : MinimumFailure C D) (g : J) (ht : (D*C) g g≠0) :
      ∃ d : J,pairTerm (D*C) g d≠0 := by
    obtain ⟨d,_,hp⟩ := minimum_nonzero_trace_partner_charThree C D hM g ht
    exact ⟨d,hp⟩
  refine FinalRanks.minimum_failure_final_dispatch A B hMin hN1
    (fun C D hM=>minimum_active_triple_zero C D hM)
    hPartner ?_ ?_ ?_ ?_
  · intro C D hM hN hrC hrD
    exact FinalRanks.rank22_impossible C D hM hN
      (minimum_active_triple_zero C D hM) hrC hrD
  · intro C D hM Q hS
    exact FinalCert.singleton_plane_of_senior_c3 CharThree.two_ne C D hM
      (hPartner C D hM) (pair_sum_charThree C D hM.1) Q hS.distinct
  · intro C D hM Q hS
    exact Q.no_double_double_rank3 hM (minimum_active_triple_zero C D hM)
      hS.z0 hS.z1 hS.z2 hS.z3
  · intro C D hM Q hS
    exact Q.no_double_single_rank3 hM (minimum_active_triple_zero C D hM)
      (Q.z 3) hS.z3_ne0 hS.z3_ne1 hS.z0 hS.z1 hS.z2 rfl

#print axioms minimum_failure_impossible_charThree
end
end SerialFour
