import SerialFour.CharThreeShearWeights

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
namespace ZeroStart
variable (H : ZeroStart A B)
include H

theorem pureF_of_cross {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (hd : ¬ActiveZero A B d) (ha : A 1 d≠0) (hb : B d 2≠0) :
    pureF A B d := by
  have hzero := H.inactive_both_zero x v y w T hd ⟨⟨1,ha⟩,⟨2,hb⟩⟩
  obtain ⟨g,hg⟩ := H.exists_activeZero
  have hA : pivotA A 0 g 0 d≠0 := by rw [H.pivotA_entry,hzero.1,mul_zero,sub_zero]; exact ha
  have hB : pivotB B 0 g d 1≠0 := by rw [H.pivotB_entry,hzero.2,zero_mul,sub_zero]; exact hb
  have hp := pure2_of_noSerial2 (H.noSerial g hg) (H.pair g hg) ⟨⟨0,hA⟩,⟨1,hB⟩⟩
  have hA2 := hp.1.resolve_left hA
  have hB1 := hp.2.resolve_right hB
  rw [H.pivotA_entry,hzero.1,mul_zero,sub_zero] at hA2
  rw [H.pivotB_entry,hzero.2,zero_mul,sub_zero] at hB1
  exact ⟨hzero.1,ha,hA2,hzero.2,hB1,hb⟩

theorem exists_pureF {x v y w : K} (T : FourTypes A B x v y w) (h2 : (2:K)≠0) :
    ∃ d, pureF A B d := by
  by_contra hn
  have hEq (d : J) : A 1 d*B d 2 =
      x*w*(shapeWeight A B x v y w 0 d+shapeWeight A B x v y w 2 d) := by
    by_cases hd : ActiveZero A B d
    · obtain ⟨ha1,ha2,hb1,hb2⟩ := H.actual_entries hd
      rcases T.classify d hd with h|h|h|h
      · have hwA := H.weights_of_A T h
        rw [h.2.1] at ha1
        rw [h.2.2.2.2] at hb2
        rw [ha1,hb2,hwA.1,hwA.2.2.1]
        ring
      · have hwB := H.weights_of_B T h
        rw [h.2.2.2.2,zero_mul] at hb2
        simp [hb2,hwB.1,hwB.2.2.1]
      · have hwC := H.weights_of_C T h
        rw [h.2.1] at ha1
        rw [h.2.2.2.2] at hb2
        rw [ha1,hb2,hwC.1,hwC.2.2.1]
        ring
      · have hwD := H.weights_of_D T h
        rw [h.2.1,zero_mul] at ha1
        simp [ha1,hwD.1,hwD.2.2.1]
    · rw [H.weight_inactive T hd 0,H.weight_inactive T hd 2,add_zero,mul_zero]
      by_contra hz
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
      exact hn ⟨d,H.pureF_of_cross T hd ha hb⟩
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 1 2) H.identity
  change (∑ d : J, A 1 d*B d 2)=0 at h0
  simp_rw [hEq] at h0
  rw [←Finset.mul_sum,Finset.sum_add_distrib,H.sum_shapeWeight,H.sum_shapeWeight] at h0
  have he : (1:K)+1=2 := by ring
  rw [he] at h0
  exact mul_ne_zero (mul_ne_zero T.xn T.wn) h2 h0

theorem exists_pureE {x v y w : K} (T : FourTypes A B x v y w) (h2 : (2:K)≠0) :
    ∃ d, pureE A B d := by
  obtain ⟨d,hd⟩ := H.transpose.exists_pureF T.transpose h2
  exact ⟨d,hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2,hd.1,hd.2.1,hd.2.2.1⟩

/-- Six actual witnesses, each with its own nonzero atom factor scales. -/
theorem six_shapes (h2 : (2:K)≠0) :
    ∃ x v y w : K, x*y=-1 ∧ v*w=-1 ∧
    (∃ d, shapeA A B x v y w d) ∧
    (∃ d, shapeB A B x v y w d) ∧
    (∃ d, shapeC A B x v y w d) ∧
    (∃ d, shapeD A B x v y w d) ∧ (∃ d, pureE A B d) ∧ (∃ d, pureF A B d) := by
  obtain ⟨x,v,y,w,T⟩ := H.four_types
  have hA := H.exists_each_shape T 0
  have hB := H.exists_each_shape T 1
  have hC := H.exists_each_shape T 2
  have hD := H.exists_each_shape T 3
  exact ⟨x,v,y,w,T.xy,T.vw,by simpa [Shape] using hA,by simpa [Shape] using hB,
    by simpa [Shape] using hC,by simpa [Shape] using hD,H.exists_pureE T h2,H.exists_pureF T h2⟩

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.six_shapes
