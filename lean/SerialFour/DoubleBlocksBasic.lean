import SerialFour.CharThreeTracedMain
import SerialFour.CharThreeScalar
import SerialFour.LowBFinish
open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure BlockDonor (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (d : J) (i ip j jp : Fin 4) : Prop where
  Ai : A i d≠0
  Aip : A ip d=A i d
  Aj : A j d=0
  Ajp : A jp d=0
  Bi : B d i≠0
  Bip : B d ip=0
  Bsum : B d i+B d j+B d jp=0

namespace BlockDonor
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {i ip j jp : Fin 4}
variable (D : BlockDonor A B g i ip j jp)
include D

theorem active : IsActive A B g := ⟨i,D.Ai,D.Bi⟩

theorem trace (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp) :
    (B*A) g g=B g i*A i g := by
  rw [Matrix.mul_apply,sum_four_distinct _ hii hij hij' hipj hipj' hjj,D.Aip,D.Aj,D.Ajp,D.Bip]
  ring

theorem column_cross_forbidden [CharP K 3] (hMin : MinimumFailure A B)
    {d : J} (hT : pairTerm (B*A) g d≠0) (hBd : B d i≠0) (hjj : j≠jp)
    (hij : i≠j) (hij' : i≠jp) : False := by
  obtain ⟨k,P⟩ := center_column_partner A B hMin (mul_ne_zero D.Ai D.Bi) hT hBd
  by_cases he : j=k
  · exact (P.gRest jp (Ne.symm hij') (fun hk=>hjj (he.trans hk.symm))).1 D.Ajp
  · exact (P.gRest j (Ne.symm hij) he).1 D.Aj

theorem two_support_overlap_impossible [CharP K 3] (hMin : MinimumFailure A B)
    (hBjp : B g jp=0) {d : J} (hT : pairTerm (B*A) g d≠0)
    (hCross : A i d≠0∨B d i≠0)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj' : ip≠jp) (hjj : j≠jp) : False := by
  rcases hCross with ha|hb
  · obtain ⟨k,P⟩ := center_row_partner A B hMin (mul_ne_zero D.Ai D.Bi) hT ha
    by_cases he : ip=k
    · exact (P.gRest jp (Ne.symm hij') (fun hk=>hipj' (he.trans hk.symm))).1 hBjp
    · exact (P.gRest ip (Ne.symm hii) he).1 D.Bip
  · exact D.column_cross_forbidden hMin hT hb hjj hij hij'

theorem cross_eval_col (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j)
    (hipj' : ip≠jp) (hjj : j≠jp) (d : J) :
    (B*A) d g=A i g*(B d i+B d ip) := by
  rw [Matrix.mul_apply,sum_four_distinct _ hii hij hij' hipj hipj' hjj,D.Aip,D.Aj,D.Ajp]
  ring

theorem cross_eval_row_target (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j)
    (hipj' : ip≠jp) (hjj : j≠jp) (d : J) (hBjp : B g jp=0) :
    (B*A) g d=B g i*(A i d-A j d) := by
  have Bj : B g j= -B g i := by linear_combination D.Bsum-hBjp
  rw [Matrix.mul_apply,sum_four_distinct _ hii hij hij' hipj hipj' hjj,D.Bip,hBjp,Bj]
  ring

/-- Two distinct centered donors in the same block cannot target the
same opposite site, provided both have two-coordinate row support. -/
theorem same_target_impossible [CharP K 3] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B)
    {h : J} (E : BlockDonor A B h ip i j jp)
    (hBjp : B g jp=0) (hBjp' : B h jp=0)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp) : False := by
  have ht := hTrace g D.active
  obtain ⟨d,_,hT⟩ := minimum_nonzero_trace_partner_charThree A B hMin g ht
  have hdIn : ¬IsActive A B d := fun hd=>hT (minimum_trace_pair_zero A B hMin g d ht (hTrace d hd))
  have hdtrace := gram_trace_zero_of_inactive A B hdIn
  have hZero : A i d=0∧B d i=0 := by
    constructor
    · by_contra hn
      exact D.two_support_overlap_impossible hMin hBjp hT (Or.inl hn) hii hij hij' hipj' hjj
    · by_contra hn
      exact D.two_support_overlap_impossible hMin hBjp hT (Or.inr hn) hii hij hij' hipj' hjj
  have hgd : (B*A) g d≠0 := by
    intro hz; apply hT; simp [pairTerm,hdtrace,hz]
  have hdg : (B*A) d g≠0 := by
    intro hz; apply hT; simp [pairTerm,hdtrace,hz]
  rw [D.cross_eval_row_target hii hij hij' hipj hipj' hjj d hBjp,hZero.1,zero_sub] at hgd
  rw [D.cross_eval_col hii hij hij' hipj hipj' hjj d,hZero.2,zero_add] at hdg
  have hAj : A j d≠0 := neg_ne_zero.mp (mul_ne_zero_iff.mp hgd).2
  have hBip : B d ip≠0 := (mul_ne_zero_iff.mp hdg).2
  have hAip := (mul_eq_zero.mp (no_active_prod A B hdIn ip)).resolve_right hBip
  have hhd : (B*A) h d≠0 := by
    rw [E.cross_eval_row_target (Ne.symm hii) hipj hipj' hij hij' hjj d hBjp',hAip,zero_sub]
    exact mul_ne_zero E.Bi (neg_ne_zero.mpr hAj)
  have hdh : (B*A) d h≠0 := by
    rw [E.cross_eval_col (Ne.symm hii) hipj hipj' hij hij' hjj d,hZero.2,add_zero]
    exact mul_ne_zero E.Ai hBip
  have hT' : pairTerm (B*A) h d≠0 := by simp [pairTerm,hdtrace,hhd,hdh]
  exact E.two_support_overlap_impossible hMin hBjp' hT' (Or.inr hBip)
    (Ne.symm hii) hipj hipj' hij' hjj

end BlockDonor
end
end SerialFour

#print axioms SerialFour.BlockDonor.same_target_impossible
