import SerialFour.CharThree.ActiveFourConditions

open Matrix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
open Classical
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The exact support inequalities needed by the natural-mask four-minor
certificate follow from the recovered N1/O classifications. The earlier
no-pure-factor result supplies support size at least two in both factors.
No characteristic-zero cast equality is involved. -/
theorem support_counts_from_N1_O
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hNoPure : ∀ (g : J) (i : Fin 4), A i g ≠ 0 → B g i ≠ 0 →
      (∃ j, j ≠ i ∧ A j g ≠ 0) ∧ (∃ j, j ≠ i ∧ B g j ≠ 0))
    (hN1 : ∀ g : J, (B*A) g g ≠ 0 →
       ∃ r : Fin 4, A r g*B g r ≠ 0 ∧ ∀ k, A k g*B g k ≠ 0 → k=r)
    (hO : ∀ g : J, (B*A) g g=0 → IsActive A B g →
      ∃ r s : Fin 4, r≠s ∧ A r g*B g r≠0 ∧ A s g*B g s≠0 ∧
        (∀ k,A k g * B g k≠0→k=r∨k=s) ∧
        (∃ i, A i g=0) ∧ (∃ i,B g i=0))
    (g : J) (hAct : IsActive A B g) :
    let x:=fun i=>A i g
    let y:=B g
    let f:=(act4 x y).card
    let a:=(supp4 x).card
    let b:=(supp4 y).card
    f≤2∧1≤f∧2≤a∧2≤b∧a≤3∧b≤3∧
      ((B*A) g g=0 → f=2)∧((B*A) g g≠0∧f=2→3≤a∧3≤b) := by
  let x:=fun i=>A i g
  let y:=B g
  change (act4 x y).card≤2 ∧ 1≤(act4 x y).card ∧
    2≤(supp4 x).card ∧ 2≤(supp4 y).card ∧
    (supp4 x).card≤3 ∧ (supp4 y).card≤3 ∧
    ((B*A) g g=0 → (act4 x y).card=2) ∧
    ((B*A) g g≠0 ∧ (act4 x y).card=2 → 3≤(supp4 x).card ∧ 3≤(supp4 y).card)
  obtain ⟨j,hAj,hBj⟩ := hAct
  obtain ⟨⟨i,hi,hAi⟩,⟨k,hk,hBk⟩⟩ := hNoPure g j hAj hBj
  have ha:=supp_ge_two x hi hAi hAj
  have hb:=supp_ge_two y hk hBk hBj
  by_cases ht : (B*A) g g=0
  · obtain ⟨r,s,hrs,hr,hs,hall,hAz,hBz⟩:=hO g ht ⟨j,hAj,hBj⟩
    have hF:=act_pair x y r s hrs hr hs hall
    rw [hF]
    exact ⟨by decide,by decide,ha,hb,supp_le_three x hAz,supp_le_three y hBz,
      fun _=>rfl,fun h=>(h.1 ht).elim⟩
  · obtain ⟨r,hr,hall⟩:=hN1 g ht
    have hF:=act_single x y r hr hall
    have hAz : ∃ i, A i g=0 := by
      by_contra hn
      push_neg at hn
      obtain ⟨s,hs,hBs⟩ := (hNoPure g r (mul_ne_zero_iff.mp hr).1
        (mul_ne_zero_iff.mp hr).2).2
      exact hs (hall s (mul_ne_zero (hn s) hBs))
    have hBz : ∃ i, B g i=0 := by
      by_contra hn
      push_neg at hn
      obtain ⟨s,hs,hAs⟩ := (hNoPure g r (mul_ne_zero_iff.mp hr).1
        (mul_ne_zero_iff.mp hr).2).1
      exact hs (hall s (mul_ne_zero hAs (hn s)))
    rw [hF]
    exact ⟨by decide,by decide,ha,hb,supp_le_three x hAz,supp_le_three y hBz,
      fun z=>(ht z).elim,fun h=>False.elim (by omega)⟩

#print axioms support_counts_from_N1_O
end
end SerialFour.CharThree
