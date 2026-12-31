import SafeSerialFour.SafeCharFour
import SafeSerialFour.SchurLift
import SafeSerialFour.ActualClassification

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem no_pure_active_of_noFlag [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) {i : Fin 4} {g : J}
    (ha : A i g≠0) (hb : B g i≠0) :
    (∃ j≠i,A j g≠0) ∧ (∃ j≠i,B g j≠0) := by
  constructor
  · by_contra hn
    push_neg at hn
    exact hNo (serial4_of_pure_active A B hAB i g ha hb (Or.inl hn))
  · by_contra hn
    push_neg at hn
    exact hNo (serial4_of_pure_active A B hAB i g ha hb (Or.inr hn))

theorem minimum_no_pure_active [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {i : Fin 4} {g : J}
    (ha : A i g≠0) (hb : B g i≠0) :
    (∃ j≠i,A j g≠0) ∧ (∃ j≠i,B g j≠0) :=
  no_pure_active_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) ha hb

theorem minimum_nonzero_trace_no_dense [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃ i,A i g=0) ∧ (∃ i,B g i=0) := by
  obtain ⟨i,ha,hb⟩ := nonzero_trace_isActive A B ht
  obtain ⟨⟨j,hji,haj⟩,⟨k,hki,hbk⟩⟩ := minimum_no_pure_active A B hMin ha hb
  constructor
  · by_contra hn
    push_neg at hn
    obtain ⟨d,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht
      (Ne.symm hki) (mul_ne_zero ha hb) (mul_ne_zero (hn k) hbk)
    obtain ⟨r,s,_,_,_,_,_,_,_,hzero,_,_,_,_,_⟩ := hp.witness
    exact hn s hzero
  · by_contra hn
    push_neg at hn
    obtain ⟨d,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin g ht
      (Ne.symm hji) (mul_ne_zero ha hb) (mul_ne_zero haj (hn j))
    obtain ⟨r,s,_,_,_,_,_,_,hzero,_,_,_,_,_,_⟩ := hp.witness
    exact hn r hzero

/-- Trace-nonzero donors have either one active row, or exactly two with
the opposite-extra structure and a unique nonzero Gram partner. -/
theorem minimum_nonzero_trace_activity [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g≠0) :
    (∃ r, A r g * B g r≠0 ∧ ∀ i, A i g*B g i≠0→i=r) ∨
    (∃ r s h, r≠s ∧ A r g*B g r≠0 ∧ A s g*B g s≠0 ∧ h≠g ∧
      OppositePartner A B g h r s ∧ pairTerm (B*A) g h=3*(B*A) g g ∧
      (∀ d≠h,pairTerm (B*A) g d=0) ∧
      (∀ i,A i g*B g i≠0→i=r∨i=s)) := by
  classical
  obtain ⟨r,ha,hb⟩ := nonzero_trace_isActive A B ht
  have hr := mul_ne_zero ha hb
  by_cases hOne : ∀ i, A i g*B g i≠0→i=r
  · exact Or.inl ⟨r,hr,hOne⟩
  · push_neg at hOne
    obtain ⟨s,hs,hsr⟩ := hOne
    obtain ⟨h,hne,hp,hT,hUniq,hAll⟩ :=
      minimum_nonzero_trace_multiply_active_shape A B hMin g ht (Ne.symm hsr) hr hs
    exact Or.inr ⟨r,s,h,Ne.symm hsr,hr,hs,hne,hp,hT,hUniq,hAll⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_no_pure_active
#print axioms SafeSerialFour.minimum_nonzero_trace_no_dense
#print axioms SafeSerialFour.minimum_nonzero_trace_activity
