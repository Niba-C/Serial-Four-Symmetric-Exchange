import SerialFour.RankThreeTracefreeCompatible
import SerialFour.RankThreeFlag

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

theorem diagonal_zero_of_compatible_noSerial2
    {A : Matrix (Fin 2) J K} {B : Matrix J (Fin 2) K}
    (hn : ¬Serial2 A B) {g h : J} (hc : Compatible2 A B g h) :
    (A*B) 0 0=0∨(A*B) 1 1=0 := by
  by_contra hboth
  push_neg at hboth
  obtain ⟨x,y,hx,hy⟩ := offdiag_pair_of_noSerial2 hn hc
  obtain ⟨d,hdA,hdB⟩ := active2_of_diag_ne_zero 0 hboth.1
  obtain ⟨e,heA,heB⟩ := active2_of_diag_ne_zero 1 hboth.2
  have hd : Diag00 A B d := by
    rcases active2_diag_of_noSerial2 hn hx hy ⟨0,hdA,hdB⟩ with H|H
    · exact H
    · exact False.elim (hdA H.1)
  have he : Diag11 A B e := by
    rcases active2_diag_of_noSerial2 hn hx hy ⟨1,heA,heB⟩ with H|H
    · exact False.elim (heA H.2.1)
    · exact H
  apply hn
  refine ⟨d,e,⟨?_,?_⟩,⟨0,hdA,hdB⟩⟩
  · simp [detA2,hd.2.1,he.1,mul_ne_zero hdA heA]
  · simp [detB2,hd.2.2.2,he.2.2.1,mul_ne_zero hdB heB]

theorem three_exhaust {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (x : Fin 3) : x=i∨x=j∨x=k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all

theorem sum_three_distinct (u : Fin 3→K) {i j k : Fin 3}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∑ x,u x)=u i+u j+u k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [Fin.sum_univ_three] <;> ring

variable (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)

theorem rankThree_active_at (hAB : A*B=1) (i : Fin 3) :
    ∃ d,A i d*B d i≠0 := by
  by_contra hn
  push_neg at hn
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M i i) hAB
  rw [Matrix.mul_apply,Matrix.one_apply_eq,Fintype.sum_eq_zero _ hn] at h
  exact zero_ne_one h

theorem tracefree_pivot_pure (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0)
    (hNo : ¬HasSerialPivot3 A B) (i : Fin 3) (g d : J)
    (ha : A i g≠0) (hb : B g i≠0)
    (hBil : IsBilateral (pivotA A i g) (pivotB B i g) d) :
    Pure2 (pivotA A i g) (pivotB B i g) d := by
  obtain ⟨p,q,hc⟩ := tracefree_pivot_compatible A B hAB hTrace i g ha hb
  exact pure2_of_noSerial2 (fun h=>hNo ⟨i,g,ha,hb,h⟩) ⟨p,q,hc⟩ hBil

structure RankThreePair (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (g : J) (i j k : Fin 3) : Prop where
  ij : i≠j
  ik : i≠k
  jk : j≠k
  ai : A i g≠0
  bi : B g i≠0
  aj : A j g≠0
  bj : B g j≠0
  zero : A k g*B g k=0
  opp : A j g*B g j= -(A i g*B g i)

theorem tracefree_active_pair (hAB : A*B=1) (hTrace : ∀d,donorTrace A B d=0)
    (hNo : ¬HasSerialPivot3 A B) (i : Fin 3) (g : J)
    (ha : A i g≠0) (hb : B g i≠0) :
    ∃ j k,RankThreePair A B g i j k := by
  obtain ⟨p,q,hc⟩ := tracefree_pivot_compatible A B hAB hTrace i g ha hb
  have hz := diagonal_zero_of_compatible_noSerial2 (fun h=>hNo ⟨i,g,ha,hb,h⟩) hc
  obtain ⟨t,ht⟩ : ∃ t : Fin 2,(pivotA A i g*pivotB B i g) t t=0 := by
    rcases hz with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  let j := i.succAbove t
  let k := i.succAbove (other2 t)
  have hij : i≠j := (i.succAbove_ne t).symm
  have hik : i≠k := (i.succAbove_ne (other2 t)).symm
  have hjk : j≠k := fun he=>other2_ne t (Fin.succAbove_right_inj.mp he)
  have hOpp : A j g*B g j= -(A i g*B g i) := by
    rw [pivot_product_apply A B hAB] at ht
    simp only [if_true] at ht
    change 1+(A j g/A i g)*(B g j/B g i)=0 at ht
    field_simp [ha,hb] at ht
    linear_combination ht
  have hn : A j g*B g j≠0 := by rw [hOpp]; exact neg_ne_zero.mpr (mul_ne_zero ha hb)
  have htr := hTrace g
  rw [donorTrace,sum_three_distinct _ hij hik hjk] at htr
  exact ⟨j,k,⟨hij,hik,hjk,ha,hb,(mul_ne_zero_iff.mp hn).1,
    (mul_ne_zero_iff.mp hn).2,by linear_combination htr-hOpp,hOpp⟩⟩

theorem pureA_other_zero {i j k : Fin 3} {g d : J}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hP : pivotA A i g 0 d=0∨pivotA A i g 1 d=0)
    (hn : A j d-(A j g/A i g)*A i d≠0) :
    A k d-(A k g/A i g)*A i d=0 := by
  obtain ⟨m,hm⟩ : ∃ m : Fin 2,pivotA A i g m d=0 := by
    rcases hP with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  change A (i.succAbove m) d-(A (i.succAbove m) g/A i g)*A i d=0 at hm
  rcases three_exhaust hij hik hjk (i.succAbove m) with he|he|he
  · exact False.elim ((i.succAbove_ne m) he)
  · rw [he] at hm
    exact False.elim (hn hm)
  · rwa [he] at hm

theorem pureB_other_zero {i j k : Fin 3} {g d : J}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hP : pivotB B i g d 0=0∨pivotB B i g d 1=0)
    (hn : B d j-B d i*(B g j/B g i)≠0) :
    B d k-B d i*(B g k/B g i)=0 := by
  obtain ⟨m,hm⟩ : ∃ m : Fin 2,pivotB B i g d m=0 := by
    rcases hP with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  change B d (i.succAbove m)-B d i*(B g (i.succAbove m)/B g i)=0 at hm
  rcases three_exhaust hij hik hjk (i.succAbove m) with he|he|he
  · exact False.elim ((i.succAbove_ne m) he)
  · rw [he] at hm
    exact False.elim (hn hm)
  · rwa [he] at hm

end
end SerialFour
#print axioms SerialFour.tracefree_active_pair
#print axioms SerialFour.pureA_other_zero
#print axioms SerialFour.pureB_other_zero
