import SerialFour.CharThree.SingletonMain
import SerialFour.FinalPartnerCancel

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- Bridge from the actual characteristic-three clone's senior support
theorems. The mixed-partner field requires the recovered N1 existence
lemma; it is not inferred from the (now zero) mixed-pair sum. -/
theorem singletonFacts_of_senior_c3
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (hPartner : ∀ g : J, (B*A) g g≠0 → ∃ d : J, pairTerm (B*A) g d≠0) :
    SingletonFacts A B := by
  refine ⟨?_,?_,?_,?_,hPartner⟩
  · intro g d hg hd
    exact senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) hg hd
  · intro g d i ha ht hb
    exact center_column_partner A B hMin ha ht hb
  · intro g d i ha ht hb
    exact center_row_partner A B hMin ha ht hb
  · intro g d i ha ht hb
    exact center_column_cancellation A B hMin ha ht hb

/-- Actual final singleton exclusion in the isolated characteristic-three
clone, using all recovered geometry and the actual mixed partner lemma. -/
theorem singleton_plane_of_senior_c3
    (hTwo : (2:K)≠0)
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B)
    (hPartner : ∀ g : J, (B*A) g g≠0 → ∃ d : J, pairTerm (B*A) g d≠0)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d)=0)
    (P : FinalRanks.NormalizedPlane A B) (zd : Function.Injective P.z) : False :=
  singleton_plane_impossible_c3 hTwo A B hMin (singletonFacts_of_senior_c3 A B hMin hPartner) hSum P zd

#print axioms singletonFacts_of_senior_c3
#print axioms singleton_plane_of_senior_c3
end
end SerialFour.FinalCert
