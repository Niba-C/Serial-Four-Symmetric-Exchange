import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleSingleAux
import SafeSerialFour.SplitMain

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]
namespace NormalizedPlane
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (P : NormalizedPlane A B)

/-- The oriented split choice excludes the two additional choices at
the duplicate centers by the already checked same-target branch. -/
theorem no_oriented_split (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    (t : K) (ht : t≠0) (ht1 : t≠1)
    (hz0 : P.z 0=0) (hz1 : P.z 1=0) (hz2 : P.z 2=1) (hz3 : P.z 3=t)
    {g h : J} (hg : Centered A B g 0) (hh : Centered A B h 1)
    (hAg : ∃c : K,c≠0∧∀k,A k g=c*(P.z k-P.z 2))
    (hAh : ∃c : K,c≠0∧∀k,A k h=c*(P.z k-P.z 3)) : False := by
  have hNoSame0 : ∀d,Centered A B d 0→¬∃c : K,c≠0∧∀k,A k d=c*(P.z k-P.z 3) := by
    intro d hd hAd
    exact P.no_same_target_three hMin t ht ht1 hz0 hz1 hz2 hz3 hd hh hAd hAh
  have hNoSame1 : ∀d,Centered A B d 1→¬∃c : K,c≠0∧∀k,A k d=c*(P.z k-P.z 2) := by
    intro d hd hAd
    exact no_double_same_target A B hMin P t ht ht1 hz0 hz1 hz2 hz3 hg hd hAg hAd
  exact P.no_split_target hMin hTriple t ht ht1 hz0 hz1 hz2 hz3
    hg hh hAg hAh hNoSame0 hNoSame1

/-- Every possible choice of the two target classes at the duplicate
coordinates in the normalized 2+1+1 configuration is impossible.
The reversed split uses an actual singleton permutation and affine
normalization (t becomes t⁻¹). -/
theorem no_double_single_rank3 (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    (t : K) (ht : t≠0) (ht1 : t≠1)
    (hz0 : P.z 0=0) (hz1 : P.z 1=0) (hz2 : P.z 2=1) (hz3 : P.z 3=t) :
    False := by
  obtain ⟨g,hg⟩:=centered_exists A B hMin.1 P.n1 0
  obtain ⟨h,hh⟩:=centered_exists A B hMin.1 P.n1 1
  rcases P.duplicate_targets hz0 hz1 hz2 hz3 (Or.inl rfl) hg with hg2|hg3
  · rcases P.duplicate_targets hz0 hz1 hz2 hz3 (Or.inr rfl) hh with hh2|hh3
    · exact no_double_same_target A B hMin P t ht ht1 hz0 hz1 hz2 hz3 hg hh hg2 hh2
    · exact P.no_oriented_split hMin hTriple t ht ht1 hz0 hz1 hz2 hz3 hg hh hg2 hh3
  · rcases P.duplicate_targets hz0 hz1 hz2 hz3 (Or.inr rfl) hh with hh2|hh3
    · obtain ⟨z0,z1,z2,z3⟩:=P.swapped_vals ht hz0 hz1 hz2 hz3
      exact (P.swapped t ht).no_oriented_split (P.swapped_minimum hMin)
        (P.swapped_triple hTriple) t⁻¹ (inv_ne_zero ht) (inv_not_one ht ht1)
        z0 z1 z2 z3
        (P.swapped_center (Or.inl rfl) hg) (P.swapped_center (Or.inr rfl) hh)
        (P.swapped_target ht (j:=2) (by simpa using hg3))
        (P.swapped_target ht (j:=3) (by simpa using hh2))
    · exact P.no_same_target_three hMin t ht ht1 hz0 hz1 hz2 hz3 hg hh hg3 hh3

end NormalizedPlane
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.no_oriented_split
#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.no_double_single_rank3
