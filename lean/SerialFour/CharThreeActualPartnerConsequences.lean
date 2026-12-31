import SerialFour.CharThreeGlobalConsequences
import SerialFour.CharThreeNThree

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- This is the sole additional premise supplied by the residual
trace-free contradiction, not a hidden replacement for an old trace sum. -/
def ActualPartnerGate (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ g,(B*A) g g≠0→∃ d,pairTerm (B*A) g d≠0

theorem minimum_tight_cut_trivial_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B)
    (S : Finset J)
    (hRank : (columnBlock A S).rank+(rowBlock B (Finset.univ\S)).rank=4) :
    columnBlock A S=0 ∨ rowBlock B (Finset.univ\S)=0 :=
  gram_tight_cut_trivial_charThree A B hMin.1 (minimum_trace_pair_zero A B hMin) H S hRank

theorem minimum_bilateral_usable_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B) (e : J) :
    ∃ f : Fin 4↪J,(A.submatrix id f).det≠0∧
      (B.submatrix f id).det≠0∧e∈Set.range f :=
  gram_bilateral_usable_charThree A B hMin.1 (minimum_trace_pair_zero A B hMin) H e
    ((minimum_bilateral A B hMin).1 e) ((minimum_bilateral A B hMin).2 e)

theorem minimum_gram_cut_nonzero_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B) (S : Finset J)
    (hS : S.Nonempty) (hT : (Finset.univ \ S).Nonempty) :
    ∃ g∈Finset.univ \ S,∃ h∈S,(B*A) g h≠0 :=
  gram_cut_nonzero_charThree A B hMin.1 (minimum_trace_pair_zero A B hMin) H
    (minimum_bilateral A B hMin).1 (minimum_bilateral A B hMin).2 S hS hT

theorem minimum_gram_strongly_connected_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B) (g h : J) :
    MatroidGap.Reach (fun i j=>(B*A) i j≠0) (fun i=>i=g) h :=
  gram_strongly_connected_charThree A B hMin.1 (minimum_trace_pair_zero A B hMin) H
    (minimum_bilateral A B hMin).1 (minimum_bilateral A B hMin).2 g h

theorem minimum_absent_pair_near_tight_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B) (g h : J)
    (hna : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hnb : ¬∃ c : K,∀ j,B h j=c*B g j)
    (hNo : ∀ f : Fin 4↪J,g∈Set.range f→h∈Set.range f→
      ¬((A.submatrix id f).det≠0∧(B.submatrix f id).det≠0)) :
    ∃ S T : Finset J,S∪T=Finset.univ∧S∩T={g,h}∧
      2≤(columnBlock A S).rank∧2≤(rowBlock B T).rank∧
      (columnBlock A S).rank+(rowBlock B T).rank=5 :=
  gram_absent_pair_near_tight_charThree A B hMin.1 (minimum_trace_pair_zero A B hMin) H g h
    ((minimum_bilateral A B hMin).1 g) ((minimum_bilateral A B hMin).2 g) hna hnb hNo

/-- All traced donors are singly active: a second active coordinate would
make every pairTerm vanish, contrary to the genuine mixed partner. -/
theorem minimum_unique_active_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B)
    (g : J) (ht : (B*A) g g≠0) (i j : Fin 4)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0) : i=j := by
  by_contra hn
  obtain ⟨d,hd⟩ := H g ht
  exact hd (minimum_multi_all_zeroT_charThree A B hMin g hn hi hj d)

theorem minimum_single_active_with_partner
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (H : ActualPartnerGate A B)
    (g : J) (ht : (B*A) g g≠0) :
    ∃ r,A r g*B g r≠0 ∧ ∀ i,A i g*B g i≠0→i=r := by
  obtain ⟨r,ha,hb⟩ := nonzero_trace_isActive A B ht
  refine ⟨r,mul_ne_zero ha hb,fun i hi=>?_⟩
  exact minimum_unique_active_with_partner A B hMin H g ht i r hi (mul_ne_zero ha hb)


end
end SerialFour
#print axioms SerialFour.minimum_bilateral_usable_with_partner
#print axioms SerialFour.minimum_single_active_with_partner
