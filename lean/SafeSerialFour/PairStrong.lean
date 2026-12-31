import SafeSerialFour.SafeCharFour
import SafeSerialFour.FlagFour

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]
namespace PairData
variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

/-- Exclude two active labels in the fixed orientation of a unique reachable pair. -/
theorem upper_unique_chart
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (h2 : Off01 U V 2) (h3 : Off10 U V 3)
    (htri : (U*V) 1 0 = 0) (hdet : (U*V).det ≠ 0)
    (hreach : C.Reach 0 1)
    (huniq : ∀ i j, C.Reach i j → (i=0∧j=1)∨(i=1∧j=0)) : ∃ e : Equiv.Perm (Fin 4), ∃ U' V', UniqueChart (C.rowPerm e) U' V' := by
  have hcross : U 1 0 * V 0 0 ≠ 0 ∨ U 1 1 * V 1 0 ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hh := htri
    simp [Matrix.mul_apply,Fin.sum_univ_four,hn.1,hn.2,h2.2.1] at hh
    exact hh.elim h3.2.1 h3.2.2.1
  rcases hcross with hc | hc
  · exact ⟨Equiv.refl _,U,V,⟨hker,hcomp,h2,h3,htri,hdet,hc,hreach,huniq⟩⟩
  · let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have he0 : e 0 = 1 := by decide
    have he1 : e 1 = 0 := by decide
    have he2 : e 2 = 2 := by decide
    have he3 : e 3 = 3 := by decide
    have hchart : UniqueChart (C.rowPerm e) (permU U e) (permV V e) := by
      refine ⟨perm_kernel hker e,perm_complements hcomp e,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [Off01,permU,permV,he2] using h2
      · simpa [Off10,permU,permV,he3] using h3
      · simpa only [perm_mul] using htri
      · simpa only [perm_mul] using hdet
      · simpa [permU,permV,he0] using hc
      · simpa [he0,he1] using reach_symm.mp hreach
      · intro i j hh
        rcases huniq (e i) (e j) (by simpa using hh) with h | h
        · exact Or.inr ⟨e.injective (h.1.trans he1.symm),e.injective (h.2.trans he0.symm)⟩
        · exact Or.inl ⟨e.injective (h.1.trans he0.symm),e.injective (h.2.trans he1.symm)⟩
    exact ⟨e,permU U e,permV V e,hchart⟩

/-- Relabel the four rows into the unique upper-triangular chart. -/
theorem upper_chart {r s t u : Fin 4}
    (hrs : r≠s) (hrt : r≠t) (hru : r≠u) (hst : s≠t) (hsu : s≠u) (htu : t≠u)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (ht : Off01 U V t) (hu : Off10 U V u)
    (htri : (U*V) 1 0=0) (hdet : (U*V).det≠0) (hreach : C.Reach r s)
    (huniq : ∀ i j, C.Reach i j → (i=r∧j=s)∨(i=s∧j=r)) : ∃ e : Equiv.Perm (Fin 4), ∃ U' V', UniqueChart (C.rowPerm e) U' V' := by
  obtain ⟨e,her,hes,het,heu⟩ := exists_perm_four r s t u hrs hrt hru hst hsu htu
  have hh : ∃ e' : Equiv.Perm (Fin 4), ∃ U' V', UniqueChart ((C.rowPerm e).rowPerm e') U' V' := by
    apply upper_unique_chart (perm_kernel hker e) (perm_complements hcomp e)
    · simpa [Off01,permU,permV,het] using ht
    · simpa [Off10,permU,permV,heu] using hu
    · simpa only [perm_mul] using htri
    · simpa only [perm_mul] using hdet
    · simpa [her,hes] using hreach
    · intro i j h
      rcases huniq (e i) (e j) (by simpa using h) with hh | hh
      · exact Or.inl ⟨e.injective (hh.1.trans her.symm),e.injective (hh.2.trans hes.symm)⟩
      · exact Or.inr ⟨e.injective (hh.1.trans hes.symm),e.injective (hh.2.trans her.symm)⟩
  obtain ⟨e',U',V',hchart⟩ := hh
  exact ⟨e'.trans e,U',V',hchart⟩

/-- Full algebraic obstruction for a genuine normalized paired quotient.
No separate purity or triangularity assumption is needed. -/
theorem unique_chart_of_projected [SafeCharFour K] {D : Type*} [Fintype D]
    (A : Matrix (Fin 2) D K) (B : Matrix D (Fin 2) K)
    {g h : D} (hNorm : NormalizedPair A B g h)
    (hC : A*B=U*V) (hdet : (U*V).det≠0)
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (hforb : ∀ i j k, C.Reach i j → k≠i → k≠j → Forbidden A B U V k)
    (hReach : ∃ i j, C.Reach i j) : ∃ e : Equiv.Perm (Fin 4), ∃ U' V', UniqueChart (C.rowPerm e) U' V' := by
  have hdetAB : (A*B).det≠0 := by rwa [hC]
  obtain ⟨r,hr⟩ := exists_not_forbidden hC hdetAB
  have hcenter i j (hh : C.Reach i j) : i=r∨j=r := by
    by_contra hn
    push_neg at hn
    exact hr (hforb i j r hh (Ne.symm hn.1) (Ne.symm hn.2))
  obtain ⟨i,j,hij⟩ := hReach
  obtain ⟨s,hs⟩ : ∃ s, C.Reach r s := by
    rcases hcenter i j hij with hi | hj
    · exact ⟨j,hi ▸ hij⟩
    · exact ⟨i,reach_symm.mp (hj ▸ hij)⟩
  have hrs := reach_ne hs
  have hoff i j k l (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k)
      (hjl : j≠l) (hkl : k≠l) (hh : C.Reach i j) :
      (Off01 U V k ∧ Off10 U V l)∨(Off10 U V k ∧ Off01 U V l) :=
    forbidden_pair_opposite hNorm (hforb i j k hh (Ne.symm hik) (Ne.symm hjk))
      (hforb i j l hh (Ne.symm hil) (Ne.symm hjl)) ((hcomp i j k l hij hik hil hjk hjl hkl).mp hh.1)
  obtain ⟨t,u,hrt,hru,hst,hsu,htu⟩ := exists_complement_pair r s hrs
  have hft := hforb r s t hs (Ne.symm hrt) (Ne.symm hst)
  have hfu := hforb r s u hs (Ne.symm hru) (Ne.symm hsu)
  have hO := hoff r s t u hrs hrt hru hst hsu htu hs
  have htri : (U*V) 0 1 = 0 ∨ (U*V) 1 0=0 := by
    rw [←hC]
    rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact triangular_of_forbidden_opposite hNorm hft hfu ht hu
    · exact triangular_of_forbidden_opposite hNorm hfu hft hu ht
  have huniq := unique_reach_of_center hker hcomp htri hdet hs hcenter hoff
  rcases htri with h | h
  · have ht' : (axisU U*axisV V) 1 0 = 0 := by simpa [axis_mul] using h
    have hd' : (axisU U*axisV V).det ≠ 0 := by simpa [axis_det] using hdet
    rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact upper_chart hrs hru hrt hsu hst (Ne.symm htu) (axis_kernel hker)
        (axis_complements hcomp) (axis_off01 hu) (axis_off10 ht) ht' hd' hs huniq
    · exact upper_chart hrs hrt hru hst hsu htu (axis_kernel hker)
        (axis_complements hcomp) (axis_off01 ht) (axis_off10 hu) ht' hd' hs huniq
  · rcases hO with ⟨ht,hu⟩ | ⟨ht,hu⟩
    · exact upper_chart hrs hrt hru hst hsu htu hker hcomp ht hu h hdet hs huniq
    · exact upper_chart hrs hru hrt hsu hst (Ne.symm htu) hker hcomp hu ht h hdet hs huniq


/-- The row of any active position is uniquely determined. -/
theorem UniqueChart.active_row_eq_zero (H : UniqueChart C U V) {i : Fin 4}
    (hi : C.Active i) : i = 0 := by
  have h1 := H.inactive13.1
  have h3 := H.inactive13.2
  have h2 : ¬ C.Active 2 := by
    rcases mul_eq_zero.mp H.cross1_zero with h|h
    · exact H.inactive2_of_bzero h
    · have hh : flipU V 1 1 = 0 := by simpa [flipU,axisU] using h
      simpa using H.flip.inactive2_of_bzero hh
  fin_cases i
  · rfl
  · exact False.elim (h1 hi)
  · exact False.elim (h2 hi)
  · exact False.elim (h3 hi)

/-- The complete ordered support shape in the unique-reachable case. -/
def OrderedSupport (C : PairData K) : Prop :=
    C.a 0 ≠ 0 ∧ C.a 1 = 0 ∧ C.a 2 ≠ 0 ∧ C.a 3 ≠ 0 ∧
    C.b 0 ≠ 0 ∧ C.b 1 ≠ 0 ∧ C.b 2 = 0 ∧ C.b 3 = 0 ∧
    C.c 0 = 0 ∧ C.c 1 ≠ 0 ∧ C.c 2 = 0 ∧ C.c 3 = 0 ∧
    C.d 0 ≠ 0 ∧ C.d 1 = 0 ∧ C.d 2 ≠ 0 ∧ C.d 3 ≠ 0 ∧
    C.pairWeight 0 1 + C.pairWeight 1 3 = 0

theorem UniqueChart.ordered_support (H : UniqueChart C U V) :
    C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨
      C.swapFactors.OrderedSupport ∨ C.swapFactors.swapLabels.OrderedSupport := by
  rcases mul_eq_zero.mp H.cross1_zero with h|h
  · rcases H.active0 with ha|hb
    · exact Or.inl (H.support_of_bzero_activeA h ha)
    · exact Or.inr (Or.inl (H.swapLabels_chart.support_of_bzero_activeA h hb))
  · have hh : flipU V 1 1 = 0 := by simpa [flipU,axisU] using h
    rcases H.flip.active0 with ha|hb
    · exact Or.inr (Or.inr (Or.inl (H.flip.support_of_bzero_activeA hh ha)))
    · exact Or.inr (Or.inr (Or.inr (H.flip.swapLabels_chart.support_of_bzero_activeA hh hb)))

end PairData

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Actual strong reachable-pair assertion: after a row permutation and
possibly swapping factors or labels, the support is exactly the specified
ordered support, with paired minor cancellation. -/
theorem senior_reachable_shape_of_noFlag [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) {g h : J} (hT : pairTerm (B*A) g h≠0)
    (hr : ∃ i j, (framePair A B g h).Reach i j) :
    ∃ e : Equiv.Perm (Fin 4),
      let C := (framePair A B g h).rowPerm e
      C.OrderedSupport ∨ C.swapLabels.OrderedSupport ∨ C.swapFactors.OrderedSupport ∨
        C.swapFactors.swapLabels.OrderedSupport := by
  obtain ⟨E⟩ := pairEndpoint_exists A B hAB hT
  obtain ⟨e,U,V,H⟩ := PairData.unique_chart_of_projected E.Ar E.Br E.normalized
    (E.atom_sum hAB) (E.UV_det_ne_zero hT) E.kernel E.complementary_tests
    (fun i j k hReach hik hjk => E.reached_external_forbidden hNo hReach hik hjk) hr
  exact ⟨e,H.ordered_support⟩

theorem reachAtMostOneA_of_noFlag [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) : ReachAtMostOneA A B := by
  intro g h hT hr i j hi hj
  obtain ⟨E⟩ := pairEndpoint_exists A B hAB hT
  obtain ⟨e,U,V,H⟩ := PairData.unique_chart_of_projected E.Ar E.Br E.normalized
    (E.atom_sum hAB) (E.UV_det_ne_zero hT) E.kernel E.complementary_tests
    (fun i j k hReach hik hjk => E.reached_external_forbidden hNo hReach hik hjk) hr
  have hi' : ((framePair A B g h).rowPerm e).Active (e.symm i) :=
    Or.inl (by
      change A (e (e.symm i)) g * B g (e (e.symm i)) ≠ 0
      rw [e.apply_symm_apply]
      exact hi)
  have hj' : ((framePair A B g h).rowPerm e).Active (e.symm j) :=
    Or.inl (by
      change A (e (e.symm j)) g * B g (e (e.symm j)) ≠ 0
      rw [e.apply_symm_apply]
      exact hj)
  exact e.symm.injective ((H.active_row_eq_zero hi').trans (H.active_row_eq_zero hj').symm)

end
end SafeSerialFour

#print axioms SafeSerialFour.senior_reachable_shape_of_noFlag
#print axioms SafeSerialFour.reachAtMostOneA_of_noFlag
