import SerialFour.CharThreeActualPartnerConsequences
import SerialFour.CharThreeNoPureFinal

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- Recovered mixed-partner fact, discharged by the actual trace-free
residual contradiction, not by 3 times the trace. -/
theorem minimum_actual_partner_gate
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : ActualPartnerGate A B := by
  intro g ht
  obtain ⟨h,_,hT⟩ := minimum_nonzero_trace_partner_charThree A B hMin g ht
  exact ⟨h,hT⟩

theorem minimum_tight_cut_trivial
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (S : Finset J) (hRank : (columnBlock A S).rank+(rowBlock B (Finset.univ\ S)).rank=4) :
    columnBlock A S=0∨rowBlock B (Finset.univ\ S)=0 :=
  minimum_tight_cut_trivial_with_partner A B hMin (minimum_actual_partner_gate A B hMin) S hRank

theorem minimum_gram_cut_nonzero
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (S : Finset J) (hS : S.Nonempty) (hT : (Finset.univ\ S).Nonempty) :
    ∃ g∈Finset.univ\ S,∃ h∈S,(B*A) g h≠0 :=
  minimum_gram_cut_nonzero_with_partner A B hMin (minimum_actual_partner_gate A B hMin) S hS hT

theorem minimum_bilateral_usable
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (e : J) :
    ∃ f : Fin 4↪J,(A.submatrix id f).det≠0∧
      (B.submatrix f id).det≠0∧e∈Set.range f :=
  minimum_bilateral_usable_with_partner A B hMin (minimum_actual_partner_gate A B hMin) e

theorem minimum_gram_strongly_connected
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g h : J) :
    MatroidGap.Reach (fun i j=>(B*A) i j≠0) (fun i=>i=g) h :=
  minimum_gram_strongly_connected_with_partner A B hMin (minimum_actual_partner_gate A B hMin) g h

theorem minimum_absent_pair_near_tight
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g h : J)
    (hna : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hnb : ¬∃ c : K,∀ j,B h j=c*B g j)
    (hNo : ∀ f : Fin 4↪J,g∈Set.range f→h∈Set.range f→
      ¬((A.submatrix id f).det≠0∧(B.submatrix f id).det≠0)) :
    ∃ S T : Finset J,S∪T=Finset.univ∧S∩T={g,h}∧
      2≤(columnBlock A S).rank∧2≤(rowBlock B T).rank∧
      (columnBlock A S).rank+(rowBlock B T).rank=5 :=
  minimum_absent_pair_near_tight_with_partner A B hMin (minimum_actual_partner_gate A B hMin)
    g h hna hnb hNo

theorem minimum_nonzero_trace_no_dense
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃i,A i g=0)∧(∃i,B g i=0) :=
  minimum_nonzero_trace_no_dense_charThree A B hMin g ht

theorem minimum_nonzero_trace_multiply_active_shape
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0)
    {r s : Fin 4} (hrs : r≠s)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0) :
    ∃ h : J,h≠g ∧ OppositePartner A B g h r s ∧
      pairTerm (B*A) g h=3*(B*A) g g ∧
      (∀d≠h,pairTerm (B*A) g d=0) ∧
      (∀i : Fin 4,A i g*B g i≠0→i=r∨i=s) :=
  minimum_nonzero_trace_multiply_active_shape_charThree A B hMin g ht hrs hr hs

theorem minimum_nonzero_trace_activity
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃r,A r g*B g r≠0 ∧ ∀i,A i g*B g i≠0→i=r) ∨
    (∃ r s h,r≠s ∧ A r g*B g r≠0 ∧ A s g*B g s≠0 ∧ h≠g ∧
      OppositePartner A B g h r s ∧ pairTerm (B*A) g h=3*(B*A) g g ∧
      (∀ d≠h,pairTerm (B*A) g d=0) ∧
      (∀i,A i g*B g i≠0→i=r∨i=s)) :=
  minimum_nonzero_trace_activity_charThree A B hMin g ht

end
end SerialFour
#print axioms SerialFour.minimum_actual_partner_gate
#print axioms SerialFour.minimum_bilateral_usable
#print axioms SerialFour.minimum_gram_strongly_connected
#print axioms SerialFour.minimum_absent_pair_near_tight
