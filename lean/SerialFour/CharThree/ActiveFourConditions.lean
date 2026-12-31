import SerialFour.ActiveFourConditions
open Matrix SerialFour.ActiveFourCert SerialFour.ActiveFourShape SerialFour.ActiveFourMasks SerialFour.ActiveFourPrefix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
open Classical
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
/-- Every prefix-check condition of the finite certificate is derived
from the actual four-donor endpoint. -/
theorem endpoint_conditions_of_support_matching
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K) 
    (f:Fin 4↪J) (hA:(A.submatrix id f).det≠0) (hB:(B.submatrix f id).det≠0)
    (n:Nat) (hTr:∀ j:Fin 4,j.val<n↔(B*A) (f j) (f j)≠0)
    (hAct:∀ j,IsActive A B (f j))
    (hCount : ∀ g : J, IsActive A B g →
      let x:=fun i=>A i g
      let y:=B g
      let f:=(act4 x y).card
      let a:=(supp4 x).card
      let b:=(supp4 y).card
      f≤2∧1≤f∧2≤a∧2≤b∧a≤3∧b≤3∧
        ((B*A) g g=0 → f=2)∧((B*A) g g≠0∧f=2→3≤a∧3≤b))
    (hMatch : ∀ i j : Fin 4,
      ((A.submatrix id f)⁻¹ j i)*((B.submatrix f id)⁻¹ i j) ≠ 0 →
      (∀ k : Fin 4, k ≠ j → ∃ s : Fin 4, s ≠ i ∧ A s (f k)*B (f k) s ≠ 0) →
      (∀ k:Fin 4,k≠j→∀ s t:Fin 4,s≠i → t≠i→
        A s (f k)*B (f k) s≠0 → A t (f k)*B (f k) t≠0 → s=t)∧
      (∀ s:Fin 4,s≠i→∀ k l:Fin 4,k≠j → l≠j→
        A s (f k)*B (f k) s≠0 → A s (f l)*B (f l) s≠0 → k=l)) :
    Conditions n (actualRow (A.submatrix id f) (B.submatrix f id)
      (A.submatrix id f)⁻¹ (B.submatrix f id)⁻¹) := by
  let X:=A.submatrix id f
  let Y:=B.submatrix f id
  let V:=X⁻¹
  let U:=Y⁻¹
  let R:=actualRow X Y V U
  change Conditions n R
  constructor
  · intro j
    have eqF:allCount R (fun r=>fwd r j.val)=(act4 (fun i=>A i (f j)) (B (f j))).card := by
      unfold allCount act4
      congr 1
      ext i
      simp [R,actual_fwd,X,Y,Matrix.submatrix_apply]
    have eqA:allCount R (fun r=>bit r.x j.val)=(supp4 (fun i=>A i (f j))).card := by
      unfold allCount supp4
      congr 1
      ext i
      simp [R,actual_x,X,Matrix.submatrix_apply]
    have eqB:allCount R (fun r=>bit r.b j.val)=(supp4 (B (f j))).card := by
      unfold allCount supp4
      congr 1
      ext i
      simp [R,actual_b,Y,Matrix.submatrix_apply]
    simp only [eqF,eqA,eqB]
    have H:=hCount (f j) (hAct j)
    dsimp at H
    refine ⟨H.1,?_,H.2.2.2.2.1,H.2.2.2.2.2.1,H.2.2.1,H.2.2.2.1,?_⟩
    · by_cases ht:j.val<n
      · simpa [ht] using H.2.1
      · have z:(B*A) (f j) (f j)=0:=by by_contra h; exact ht ((hTr j).mpr h)
        simp [ht,H.2.2.2.2.2.2.1 z]
    · intro h
      exact H.2.2.2.2.2.2.2 ⟨(hTr j).mp h.1,h.2⟩
  · intro i j hr hret
    have revN:V j i*U i j≠0 := (actual_rev X Y V U i j).mp hr
    have retain(k:Fin 4)(hk:k≠j) : ∃s:Fin 4,s≠i∧A s (f k)*B (f k) s≠0 := by
      obtain ⟨s,hs,hf⟩ := hret k hk
      exact ⟨s,hs,(actual_fwd X Y V U s k).mp hf⟩
    obtain ⟨h1,h2⟩:=hMatch i j revN retain
    exact ⟨fun k hk s t hs ht a b=>h1 k hk s t hs ht
      ((actual_fwd X Y V U s k).mp a) ((actual_fwd X Y V U t k).mp b),
      fun s hs k l hk hl a b=>h2 s hs k l hk hl
      ((actual_fwd X Y V U s k).mp a) ((actual_fwd X Y V U s l).mp b)⟩


#print axioms endpoint_conditions_of_support_matching
end
end SerialFour.CharThree
