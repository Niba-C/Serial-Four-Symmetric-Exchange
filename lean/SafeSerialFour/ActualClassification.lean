import SafeSerialFour.SafeCharFour
import SafeSerialFour.PairStrong
import SafeSerialFour.AtomClassification
import SafeSerialFour.ActualNearTight
import SafeSerialFour.GramConnected

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem serialFlag_iff_serial4 (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) :
    SerialFlag A B ↔ Serial4 A B := Iff.rfl

theorem minimum_noFlag (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) : ¬SerialFlag A B :=
  fun h => hMin.2.1 ((serialFlag_iff_serial4 A B).mp h)

theorem nonzero_trace_isActive (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {g : J} (ht : (B*A) g g ≠ 0) : IsActive A B g := by
  by_contra hn
  apply ht
  rw [Matrix.mul_apply]
  apply Fintype.sum_eq_zero
  intro i
  by_contra hh
  exact hn ⟨i,(mul_ne_zero_iff.mp hh).2,(mul_ne_zero_iff.mp hh).1⟩

theorem trace_pair_zero_of_noFlag [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hAB : A*B=1) (hNo : ¬SerialFlag A B) :
    ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0 :=
  fun g h hg hh => senior_pair_zero_of_noFlag A B hAB hNo
    (nonzero_trace_isActive A B hg) (nonzero_trace_isActive A B hh)

theorem minimum_trace_pair_zero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) :
    ∀ g h, (B*A) g g ≠ 0 → (B*A) h h ≠ 0 → pairTerm (B*A) g h = 0 :=
  trace_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)

theorem minimum_zero_trace_active_all_pair_zero [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g = 0)
    (ha : ∃ i, A i g * B g i ≠ 0) :
    ∀ h, pairTerm (B*A) g h = 0 :=
  zero_trace_active_all_pair_zero A B hMin
    (reachAtMostOneA_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)) g ht ha

theorem minimum_nonzero_trace_multiply_active_shape [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g ≠ 0)
    {r s : Fin 4} (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0) :
    ∃ h : J, h ≠ g ∧ OppositePartner A B g h r s ∧
      pairTerm (B*A) g h = 3*(B*A) g g ∧
      (∀ d ≠ h, pairTerm (B*A) g d = 0) ∧
      (∀ i : Fin 4, A i g * B g i ≠ 0 → i=r∨i=s) :=
  nonzero_trace_multiply_active_shape A B hMin
    (reachAtMostOneA_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)) g ht hrs hr hs

theorem minimum_bilateral_usable [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (e : J) :
    ∃ f : Fin 4 ↪ J, (A.submatrix id f).det ≠ 0 ∧
      (B.submatrix f id).det ≠ 0 ∧ e ∈ Set.range f :=
  gram_bilateral_usable A B hMin.1 (minimum_trace_pair_zero A B hMin) e
    ((minimum_bilateral A B hMin).1 e) ((minimum_bilateral A B hMin).2 e)

theorem minimum_gram_strongly_connected [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g h : J) :
    MatroidGap.Reach (fun i j => (B*A) i j ≠ 0) (fun i => i=g) h :=
  gram_strongly_connected A B hMin.1 (minimum_trace_pair_zero A B hMin)
    (minimum_bilateral A B hMin).1 (minimum_bilateral A B hMin).2 g h

theorem minimum_absent_pair_near_tight [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (g h : J)
    (hna : ¬ ∃ c : K, ∀ i, A i h = c * A i g)
    (hnb : ¬ ∃ c : K, ∀ j, B h j = c * B g j)
    (hNo : ∀ f : Fin 4 ↪ J, g ∈ Set.range f → h ∈ Set.range f →
      ¬ ((A.submatrix id f).det ≠ 0 ∧ (B.submatrix f id).det ≠ 0)) :
    ∃ S T : Finset J, S ∪ T=Finset.univ ∧ S∩T={g,h} ∧
      2 ≤ (columnBlock A S).rank ∧ 2 ≤ (rowBlock B T).rank ∧
      (columnBlock A S).rank + (rowBlock B T).rank = 5 :=
  gram_absent_pair_near_tight A B hMin.1 (minimum_trace_pair_zero A B hMin) g h
    ((minimum_bilateral A B hMin).1 g) ((minimum_bilateral A B hMin).2 g) hna hnb hNo

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_zero_trace_active_all_pair_zero
#print axioms SafeSerialFour.minimum_nonzero_trace_multiply_active_shape
#print axioms SafeSerialFour.minimum_bilateral_usable
#print axioms SafeSerialFour.minimum_gram_strongly_connected
#print axioms SafeSerialFour.minimum_absent_pair_near_tight
