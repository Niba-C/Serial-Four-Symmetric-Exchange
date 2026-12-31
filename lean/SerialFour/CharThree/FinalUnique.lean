import SerialFour.SingletonTypeLists
import SerialFour.SingletonCycleTypes
import SerialFour.MinimalAtoms

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
open SerialFour.FinalCert
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Minimum identity-frame atoms cannot be proportional with nonzero
scales. This is a field-independent use of the actual minimum predicate. -/
theorem proportional_minimum_atoms_same
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {d u : J} {s t : K}
    (hs : s ≠ 0) (he : s • donorAtom A B d = t • donorAtom A B u) : d = u := by
  classical
  by_contra hne
  let coeff : J → K := fun j => (if j = d then s else 0) - (if j = u then t else 0)
  have hsum : (∑ j : J, coeff j • donorAtom A B j) = 0 := by
    calc
      _ = (∑ j : J, (if j = d then s else 0) • donorAtom A B j) -
          (∑ j : J, (if j = u then t else 0) • donorAtom A B j) := by
        simp only [coeff,sub_smul,Finset.sum_sub_distrib]
      _ = s • donorAtom A B d - t • donorAtom A B u := by
        congr 1
        · rw [Finset.sum_eq_single d]
          · simp
          · intro j _ hj; simp [hj]
          · simp
        · rw [Finset.sum_eq_single u]
          · simp
          · intro j _ hj; simp [hj]
          · simp
      _ = 0 := sub_eq_zero.mpr he
  have hz := Fintype.linearIndependent_iff.mp (minimum_atoms_independent A B hMin) coeff hsum d
  exact hs (by simpa [coeff,hne] using hz)

/-- A fixed actual representative determines at most one donor in a
minimum failure; independent choices of nonzero factor scales do not
create a new projective atom. -/
theorem same_rep_unique
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {d u : J} {R : AtomRep K}
    (hd : HasRep A B d R) (hu : HasRep A B u R) : d = u := by
  obtain ⟨a,b,an,bn,ae,be⟩ := hd
  obtain ⟨c,e,cn,en,ce,ee⟩ := hu
  apply proportional_minimum_atoms_same A B hMin (s:=c*e) (t:=a*b) (mul_ne_zero cn en)
  ext i j
  change (c*e)*(A i d*B d j) = (a*b)*(A i u*B u j)
  rw [ae i,be j,ce i,ee j]
  ring

/-- A genuine nonzero mixed partner in one projective direction contradicts
the characteristic-three zero pair-sum. Both the actual existence and the
actual classified representative are explicit hypotheses. -/
theorem unique_mixed_rep_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (R : AtomRep K)
    (hExists : ∃ d : J, pairTerm (B*A) g d ≠ 0)
    (hSum : (∑ d : J, pairTerm (B*A) g d) = 0)
    (hClass : ∀ d : J, pairTerm (B*A) g d ≠ 0 → HasRep A B d R) : False := by
  classical
  obtain ⟨d,hd⟩ := hExists
  have hD := hClass d hd
  have hz (u : J) (hu : u ≠ d) : pairTerm (B*A) g u = 0 := by
    by_contra hn
    exact hu (same_rep_unique A B hMin (hClass u hn) hD)
  rw [Finset.sum_eq_single d] at hSum
  · exact hd hSum
  · intro u _ hu
    exact hz u hu
  · simp

/-- In the 1000 functional graph the center 2 has exactly one possible
actual partner representation. The existing literal type-list reduction
is characteristic-free. No summed nonzero scalar3 is used. -/
theorem singleton1000_impossible_of_types [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (x y : K) (n : Fin 4 → J)
    (hPartner : ∀ g : J, (B*A) g g ≠ 0 → ∃ d : J, pairTerm (B*A) g d ≠ 0)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d) = 0)
    (C : Chosen A B (zxy x y) f1000 n)
    (hTypes : ∀ d : J, pairTerm (B*A) (n 2) d ≠ 0 →
       PartnerTypes A B (zxy x y) f1000 2 1 3 d) : False := by
  apply unique_mixed_rep_impossible A B hMin (n 2)
    (Ctype (zxy x y) f1000 2 1 3)
    (hPartner _ (C.n_trace_nonzero 2)) (hSum _)
  intro d hd
  exact (types1000_2 A B x y d).mp (hTypes d hd)

/-- For the four-cycle singleton function all A/C options are eliminated
by the existing determinant certificates; at center 0 only the literal
cycleB direction remains. The char3 zero-sum is then already impossible. -/
theorem singleton1230_impossible_of_onlyB [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (x y : K) (n : Fin 4 → J)
    (hPartner : ∀ g : J, (B*A) g g ≠ 0 → ∃ d : J, pairTerm (B*A) g d ≠ 0)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d) = 0)
    (C : Chosen A B (zxy x y) f1230 n)
    (hOnlyB : ∀ d : J, pairTerm (B*A) (n 0) d ≠ 0 →
       HasRep A B d (cycleB 0)) : False := by
  exact unique_mixed_rep_impossible A B hMin (n 0) (cycleB 0)
    (hPartner _ (C.n_trace_nonzero 0)) (hSum _) hOnlyB

#print axioms proportional_minimum_atoms_same
#print axioms same_rep_unique
#print axioms unique_mixed_rep_impossible
#print axioms singleton1000_impossible_of_types
#print axioms singleton1230_impossible_of_onlyB
end
end SerialFour.CharThree
