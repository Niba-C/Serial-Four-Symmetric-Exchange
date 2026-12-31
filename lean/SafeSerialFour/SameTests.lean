import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameScale
import SafeSerialFour.OrderedLocal

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The invariant test facts needed in a same-center chart. Each field
is proved on the actual original minimum failure, then transported by
nonzero column/row scales. No scaled AB=1 hypothesis is used. -/
structure SameTests (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop where
  noFlag : ¬SerialFlag A B
  activePair : ∀ g h : J, (∃i,A i g*B g i≠0) → (∃i,A i h*B h i≠0) →
    pairTerm (B*A) g h=0
  oPair : ∀ g : J, (B*A) g g=0 → (∃i,A i g*B g i≠0) → ∀ h, pairTerm (B*A) g h=0
  noPure : ∀ i g, A i g*B g i≠0 → (∃j≠i,A j g≠0)∧(∃j≠i,B g j≠0)
  hasActive : ∀ i, ∃g,A i g*B g i≠0
  fullOfTriple : ∀ g h p, tripleTerm (B*A) g h p≠0 → ∃q,PairedFull A B g h p q
  partner : ∀ g r s, r≠s → (B*A) g g≠0 → A r g*B g r≠0 → A s g*B g s≠0 →
    ∃h,OppositePartner A B g h r s
  allRetain : ∀ (r s k l : Fin 4) (g h p q : J),
    r≠s → r≠k → r≠l → s≠k → s≠l → k≠l →
    PairedTriple A B r s k g h p → PairedFull A B g h p q →
    (∀ d : Fin 3,∃ i : Fin 3,
      A ((![r,s,k] : Fin 3→Fin 4) i) ((![g,h,p] : Fin 3→J) d)*
        B ((![g,h,p] : Fin 3→J) d) ((![r,s,k] : Fin 3→Fin 4) i)≠0) → False

theorem scaled_sameTests [SafeCharFour K] (A : Matrix (Fin 4) J K)
    (B : Matrix J (Fin 4) K) (hM : MinimumFailure A B) (w : TestScale J K) :
    SameTests (testA w A) (testB w B) := by
  refine ⟨fun h=>minimum_noFlag A B hM ((testFlag_iff w A B).mp h),
    min_test_active_pair w A B hM,min_test_O_pair w A B hM,?_,
    min_test_has_active w A B hM,?_,?_,?_⟩
  · intro i g hi
    exact min_test_no_pure w A B hM hi
  · intro g h p ht
    exact min_test_endpoint w A B hM ht
  · intro g r s hrs ht hr hs
    obtain ⟨h,_,H,_,_,_⟩:=minimum_nonzero_trace_multiply_active_shape A B hM g
      (testGram_ne w A B g g |>.mp ht) hrs
      ((test_active_at w A B r g).mp hr) ((test_active_at w A B s g).mp hs)
    obtain ⟨i,j,hij,hir,his,hjr,hjs,hAg,hBg,hAj,hBj,hAh,hBh,hAp,hBp,hall⟩:=H.witness
    exact ⟨h,⟨⟨i,j,hij,hir,his,hjr,hjs,
      (testA_ne w A i g).mpr hAg,(testB_zero w B g i).mpr hBg,
      (testA_zero w A j g).mpr hAj,(testB_ne w B g j).mpr hBj,
      (testA_ne w A j h).mpr hAh,(testB_ne w B h i).mpr hBh,
      fun k hk=>(testA_zero w A k h).mpr (hAp k hk),
      fun k hk=>(testB_zero w B h k).mpr (hBp k hk),hall⟩⟩⟩
  · intro r s k l g h p q hrs hrk hrl hsk hsl hkl ht hf ha
    apply ordered_all_retain_impossible A B hM hrs hrk hrl hsk hsl hkl
      ((test_triple w A B).mp ht) ((test_full w A B).mp hf)
    intro d
    obtain ⟨i,hi⟩:=ha d
    exact ⟨i,(test_active_at w A B _ _).mp hi⟩

namespace SameTests
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (T : SameTests A B)
include T

theorem triple_rows {g h p : J} (ht : tripleTerm (B*A) g h p≠0) :
    PairedTriple A B 0 1 2 g h p ∨ PairedTriple A B 0 1 3 g h p ∨
      PairedTriple A B 0 2 3 g h p ∨ PairedTriple A B 1 2 3 g h p :=
  tripleTerm_has_paired_rows _ _ ht

theorem forbids_chain [SafeCharFour K] {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hr : (framePair A B g h).Reach r s)
    (ht : PairedTriple A B r s k g h p) (hf : PairedFull A B g h p q) : False :=
  T.noFlag (serialFlag_of_reached_chain4 hrs hrk hrl hsk hsl hkl hr ht hf)

theorem noLocal [SafeCharFour K] {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (ht : PairedTriple A B r s k g h p) (hf : PairedFull A B g h p q) :
    NoLocalReach (A.submatrix ![r,s,k] ![g,h,p]) (B.submatrix ![g,h,p] ![r,s,k]) :=
  pairedTriple_no_localReach _ _ T.noFlag hrs hrk hrl hsk hsl hkl ht hf

theorem denseTriple_forbidden [SafeCharFour K] {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (ht : PairedTriple A B r s k g h p) (hf : PairedFull A B g h p q)
    (hg : A r g*B g r≠0) (hs : A s g*B g s≠0)
    (he : A k g≠0∨B g k≠0) : False := by
  let al := A.submatrix (![r,s,k] : Fin 3→Fin 4) (![g,h,p]:Fin 3→J)
  let bl := B.submatrix (![g,h,p] : Fin 3→J) (![r,s,k]:Fin 3→Fin 4)
  have hr' : al 0 0*bl 0 0≠0 := hg
  have hs' : al 1 0*bl 0 1≠0 := hs
  have he' : al 2 0≠0∨bl 0 2≠0 := he
  obtain ⟨i,j,x,hx⟩:=dense_local3_reach_two al bl ht.1 ht.2
    (i:=0) (j:=1) (k:=2) (g:=0) (by decide) (by decide) (by decide) hr' hs' he'
  exact T.noLocal hrs hrk hrl hsk hsl hkl ht hf i j 0 x hx

end SameTests
end
end SafeSerialFour

#print axioms SafeSerialFour.scaled_sameTests
#print axioms SafeSerialFour.SameTests.denseTriple_forbidden
