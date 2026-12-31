import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Coordinates
import SerialFour.Source23Viable

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
open PairData
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem other_four (c i j l r : Fin 4)
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l) :
    r=c ∨ r=i ∨ r=j ∨ r=l := by
  obtain ⟨e,h0,h1,h2,h3⟩ := PairData.exists_perm_four c i j l hci hcj hcl hij hil hjl
  obtain ⟨a,ha⟩ := e.surjective r
  fin_cases a
  · exact Or.inl (ha.symm.trans h0)
  · exact Or.inr (Or.inl (ha.symm.trans h1))
  · exact Or.inr (Or.inr (Or.inl (ha.symm.trans h2)))
  · exact Or.inr (Or.inr (Or.inr (ha.symm.trans h3)))

/-- A missing B coordinate cannot be the center of two reached pairs
if the exterior singleton has nonzero B. The quotient need not have
invertible aggregate. -/
theorem kernel_star_B {g d : J}
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g d).Kernel U V)
    {c i j l : Fin 4}
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hi : Off01 U V i) (hj : Off01 U V j) (hl : Off10 U V l)
    (hcB : B g c=0) (hlB : B g l≠0) : False := by
  have he := congrFun hk.2.2.1 0
  change (∑ r : Fin 4, B g r * V r 0)=0 at he
  rw [Finset.sum_eq_single l] at he
  · exact mul_ne_zero hlB hl.2.2.1 he
  · intro r _ hr
    rcases other_four c i j l r hci hcj hcl hij hil hjl with h | h | h | h
    · rw [h,hcB,zero_mul]
    · rw [h,hi.2.2.1,mul_zero]
    · rw [h,hj.2.2.1,mul_zero]
    · exact False.elim (hr h)
  · simp

theorem kernel_star_A {g d : J}
    (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
    (hk : (framePair A B g d).Kernel U V)
    {c i j l : Fin 4}
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hi : Off01 U V i) (hj : Off01 U V j) (hl : Off10 U V l)
    (hcA : A c g=0) (hlA : A l g≠0) : False := by
  have he := congrFun hk.1 1
  change (∑ r : Fin 4, U 1 r * A r g)=0 at he
  rw [Finset.sum_eq_single l] at he
  · exact mul_ne_zero hl.2.1 hlA he
  · intro r _ hr
    rcases other_four c i j l r hci hcj hcl hij hil hjl with h | h | h | h
    · rw [h,hcA,mul_zero]
    · rw [h,hi.2.1,zero_mul]
    · rw [h,hj.2.1,zero_mul]
    · exact False.elim (hr h)
  · simp

theorem no_star_of_missing [CharP K 3] {g d : J} (E : PairEndpoint A B g d)
    (hNo : ¬SerialFlag A B) {c i j l : Fin 4}
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hMissing : (A c g=0 ∧ A l g≠0) ∨ (B g c=0 ∧ B g l≠0))
    (hi : (framePair A B g d).Reach c i)
    (hj : (framePair A B g d).Reach c j) : False := by
  have hfi := E.reached_external_forbidden hNo hj hci.symm hij
  have hfj := E.reached_external_forbidden hNo hi hcj.symm hij.symm
  have hfl := E.reached_external_forbidden hNo hi hcl.symm hil.symm
  have hci' := (E.complementary_tests c j i l hcj hci hcl hij.symm hjl hil).mp hj.1
  have hcj' := (E.complementary_tests c i j l hci hcj hcl hij hil hjl).mp hi.1
  rcases forbidden_pair_opposite E.normalized hfi hfl hci' with ⟨hi',hl'⟩ | ⟨hi',hl'⟩
  · have hj' : Off01 E.U E.V j := by
      rcases forbidden_pair_opposite E.normalized hfj hfl hcj' with hh | hh
      · exact hh.1
      · exact False.elim (hh.2.1 hl'.1)
    rcases hMissing with ⟨hc,hl⟩ | ⟨hc,hl⟩
    · exact kernel_star_A A B E.U E.V E.kernel hci hcj hcl hij hil hjl hi' hj' hl' hc hl
    · exact kernel_star_B A B E.U E.V E.kernel hci hcj hcl hij hil hjl hi' hj' hl' hc hl
  · have hj' : Off10 E.U E.V j := by
      rcases forbidden_pair_opposite E.normalized hfj hfl hcj' with hh | hh
      · exact False.elim (hl'.1 hh.2.1)
      · exact hh.1
    rcases hMissing with ⟨hc,hl⟩ | ⟨hc,hl⟩
    · exact kernel_star_A A B (axisU E.U) (axisV E.V) (axis_kernel E.kernel)
        hci hcj hcl hij hil hjl (axis_off01 hi') (axis_off01 hj') (axis_off10 hl') hc hl
    · exact kernel_star_B A B (axisU E.U) (axisV E.V) (axis_kernel E.kernel)
        hci hcj hcl hij hil hjl (axis_off01 hi') (axis_off01 hj') (axis_off10 hl') hc hl

/-- Two disjoint reachable pairs force the missing A coordinate to be
paired with another nonzero A coordinate by the opposite-axis grouping. -/
theorem no_disjoint_reach [CharP K 3] {g d : J} (E : PairEndpoint A B g d)
    (hNo : ¬SerialFlag A B) {c i j l : Fin 4}
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hcA : A c g=0) (hiA : A i g≠0) (hjA : A j g≠0) (hlA : A l g≠0)
    (h1 : (framePair A B g d).Reach c i)
    (h2 : (framePair A B g d).Reach j l) : False := by
  have hfc := E.reached_external_forbidden hNo h2 hcj hcl
  have hfi := E.reached_external_forbidden hNo h2 hij hil
  have hfj := E.reached_external_forbidden hNo h1 hcj.symm hij.symm
  have hfl := E.reached_external_forbidden hNo h1 hcl.symm hil.symm
  have hc1 := (E.complementary_tests j l c i hjl hcj.symm hij.symm hcl.symm hil.symm hci).mp h2.1
  have hc2 := (E.complementary_tests c i j l hci hcj hcl hij hil hjl).mp h1.1
  have H : ∀ (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K),
      (framePair A B g d).Kernel U V → Off01 U V c → Off10 U V i →
      ((Off01 U V j ∧ Off10 U V l) ∨ (Off10 U V j ∧ Off01 U V l)) → False := by
    intro U V hk hc hi hrest
    have he := congrFun hk.1 0
    change (∑ r : Fin 4, U 0 r * A r g)=0 at he
    rcases hrest with ⟨hj,hl⟩ | ⟨hj,hl⟩
    · rw [Finset.sum_eq_single j] at he
      · exact mul_ne_zero hj.1 hjA he
      · intro r _ hr
        rcases other_four c i j l r hci hcj hcl hij hil hjl with h | h | h | h
        · rw [h,hcA,mul_zero]
        · rw [h,hi.1,zero_mul]
        · exact False.elim (hr h)
        · rw [h,hl.1,zero_mul]
      · simp
    · rw [Finset.sum_eq_single l] at he
      · exact mul_ne_zero hl.1 hlA he
      · intro r _ hr
        rcases other_four c i j l r hci hcj hcl hij hil hjl with h | h | h | h
        · rw [h,hcA,mul_zero]
        · rw [h,hi.1,zero_mul]
        · rw [h,hj.1,zero_mul]
        · exact False.elim (hr h)
      · simp
  rcases forbidden_pair_opposite E.normalized hfc hfi hc1 with ⟨hc,hi⟩ | ⟨hc,hi⟩
  · exact H E.U E.V E.kernel hc hi (forbidden_pair_opposite E.normalized hfj hfl hc2)
  · apply H (axisU E.U) (axisV E.V) (axis_kernel E.kernel) (axis_off01 hc) (axis_off10 hi)
    rcases forbidden_pair_opposite E.normalized hfj hfl hc2 with ⟨hj,hl⟩ | ⟨hj,hl⟩
    · exact Or.inr ⟨axis_off10 hj,axis_off01 hl⟩
    · exact Or.inl ⟨axis_off01 hj,axis_off10 hl⟩

#print axioms no_star_of_missing
#print axioms no_disjoint_reach

end SerialFour.Source33
