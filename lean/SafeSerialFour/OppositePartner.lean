import SafeSerialFour.SafeCharFour
import SafeSerialFour.MinimalAtoms
import SafeSerialFour.PairArithmetic
import SafeSerialFour.ProjectionPair

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Literal two-atom restriction of the global matrices. -/
def framePair (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) : PairData K :=
  ⟨fun i => A i g,fun i => B g i,fun i => A i h,fun i => B h i⟩

theorem framePair_gram (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) : (framePair A B g h).gramDet = pairTerm (B*A) g h := by
  unfold PairData.gramDet PairData.traceA PairData.traceB PairData.crossR
    PairData.crossS PairData.alpha PairData.beta PairData.r PairData.s
    pairTerm framePair
  simp only [Matrix.mul_apply]
  have hA : (∑ i, A i g * B g i) = ∑ i, B g i * A i g := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hB : (∑ i, A i h * B h i) = ∑ i, B h i * A i h := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR : (∑ i, A i g * B h i) = ∑ i, B h i * A i g := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hS : (∑ i, A i h * B g i) = ∑ i, B g i * A i h := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hA,hB,hR,hS]
  ring

/-- The part of the senior reachable-pair theorem needed by the nonzero
partners of a multiply-active donor. It is deliberately a named explicit
hypothesis until the actual quotient theorem supplies it. -/
def ReachAtMostOneA (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ g h : J, pairTerm (B*A) g h ≠ 0 →
    (∃ i j, (framePair A B g h).Reach i j) →
    ∀ r s : Fin 4, A r g * B g r ≠ 0 → A s g * B g s ≠ 0 → r = s

/-- Exact opposite-extra support of a nonzero Gram partner of a donor
already active at two distinct prescribed coordinates. -/
structure OppositePartner (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h : J) (r s : Fin 4) : Prop where
  witness : ∃ i j : Fin 4, i ≠ j ∧ i ≠ r ∧ i ≠ s ∧ j ≠ r ∧ j ≠ s ∧
    A i g ≠ 0 ∧ B g i = 0 ∧ A j g = 0 ∧ B g j ≠ 0 ∧
    A j h ≠ 0 ∧ B h i ≠ 0 ∧
    (∀ k, k ≠ j → A k h = 0) ∧ (∀ k, k ≠ i → B h k = 0) ∧
    (∀ k, k = r ∨ k = s ∨ k = i ∨ k = j)

theorem four_exhaust {r s i j : Fin 4} (hrs : r ≠ s)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) (hij : i ≠ j) :
    ∀ k : Fin 4, k = r ∨ k = s ∨ k = i ∨ k = j := by
  classical
  intro k
  by_contra hn
  push_neg at hn
  have hcard : ({r,s,i,j,k} : Finset (Fin 4)).card = 5 := by
    simp [hrs,Ne.symm hir,Ne.symm his,Ne.symm hjr,Ne.symm hjs,hij,
      Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2.1,Ne.symm hn.2.2.2]
  have hh := Finset.card_le_univ ({r,s,i,j,k} : Finset (Fin 4))
  rw [hcard,Fintype.card_fin] at hh
  omega

/-- No-reach crossing witnesses force the exact opposite-extra structure:
the partner is pure on distinct extra coordinates, with zeros at both
active coordinates of the original atom. -/
theorem opposite_partner_of_nonreach [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {g h : J} {r s : Fin 4} (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hT : pairTerm (B*A) g h ≠ 0)
    (hNo : ∀ i j, ¬ (framePair A B g h).Reach i j) :
    OppositePartner A B g h r s := by
  let C := framePair A B g h
  have hT' : C.gramDet ≠ 0 := by
    rw [show C.gramDet = pairTerm (B*A) g h from framePair_gram A B g h]
    exact hT
  have hr' : C.Active r := Or.inl hr
  have hs' : C.Active s := Or.inl hs
  obtain ⟨i,j,hij,hi,hj,hir,hjs⟩ :=
    PairData.inactive_crossing_witnesses (C := C) hNo hT'
  have hir' : i ≠ r := fun e => hi (e.symm ▸ hr')
  have his' : i ≠ s := fun e => hi (e.symm ▸ hs')
  have hjr' : j ≠ r := fun e => hj (e.symm ▸ hr')
  have hjs' : j ≠ s := fun e => hj (e.symm ▸ hs')
  obtain ⟨hia,hib⟩ := PairData.notActive_iff.mp hi
  obtain ⟨hja,hjb⟩ := PairData.notActive_iff.mp hj
  obtain ⟨hig,hih⟩ := mul_ne_zero_iff.mp hir
  obtain ⟨hjh,hjg⟩ := mul_ne_zero_iff.mp hjs
  have hBi : B g i = 0 := (mul_eq_zero.mp hia).resolve_left hig
  have hAi : A i h = 0 := (mul_eq_zero.mp hib).resolve_right hih
  have hAj : A j g = 0 := (mul_eq_zero.mp hja).resolve_right hjg
  have hBj : B h j = 0 := (mul_eq_zero.mp hjb).resolve_left hjh
  obtain ⟨hrR,hrS⟩ := PairData.crossing_zero_of_active_of_noReach (C := C) hNo hT' hr'
  obtain ⟨hsR,hsS⟩ := PairData.crossing_zero_of_active_of_noReach (C := C) hNo hT' hs'
  have hAr : A r h = 0 := (mul_eq_zero.mp hrS).resolve_right (mul_ne_zero_iff.mp hr).2
  have hBr : B h r = 0 := (mul_eq_zero.mp hrR).resolve_left (mul_ne_zero_iff.mp hr).1
  have hAs : A s h = 0 := (mul_eq_zero.mp hsS).resolve_right (mul_ne_zero_iff.mp hs).2
  have hBs : B h s = 0 := (mul_eq_zero.mp hsR).resolve_left (mul_ne_zero_iff.mp hs).1
  have hall := four_exhaust hrs hir' his' hjr' hjs' hij
  constructor
  refine ⟨i,j,hij,hir',his',hjr',hjs',hig,hBi,hAj,hjg,hjh,hih,?_,?_,hall⟩
  · intro k hk
    rcases hall k with h|h|h|h
    · simpa [h] using hAr
    · simpa [h] using hAs
    · simpa [h] using hAi
    · exact False.elim (hk h)
  · intro k hk
    rcases hall k with h|h|h|h
    · simpa [h] using hBr
    · simpa [h] using hBs
    · exact False.elim (hk h)
    · simpa [h] using hBj

theorem opposite_partner [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hReach : ReachAtMostOneA A B)
    {g h : J} {r s : Fin 4} (hrs : r ≠ s)
    (hr : A r g * B g r ≠ 0) (hs : A s g * B g s ≠ 0)
    (hT : pairTerm (B*A) g h ≠ 0) :
    OppositePartner A B g h r s := by
  apply opposite_partner_of_nonreach A B hrs hr hs hT
  intro i j hij
  exact hrs (hReach g h hT ⟨i,j,hij⟩ r s hr hs)

#print axioms framePair_gram
#print axioms four_exhaust
#print axioms opposite_partner_of_nonreach
#print axioms opposite_partner

end SafeSerialFour
