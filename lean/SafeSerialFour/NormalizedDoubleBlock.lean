import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleCycleFinish
import SafeSerialFour.FinalRadical
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

namespace NormalizedPlane
variable (P : NormalizedPlane A B)
include P

theorem block_of_center {i ip j jp : Fin 4} {d : J}
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hZP : P.z i=P.z ip) (hZQ : P.z j=P.z jp) (hZ : P.z i≠P.z j)
    (hd : Centered A B d i) : BlockDonor A B d i ip j jp := by
  obtain ⟨u,v,c,hu,hZuv,hc,hForm⟩ := P.column_shape d (hd.active A B)
  have hu' := hd.2 u hu.1
  subst u
  have hZv : P.z v=P.z j := by
    rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj v with he|he|he|he
    · exact False.elim (hZuv (by rw [he]))
    · exact False.elim (hZuv (he.symm ▸ hZP))
    · exact congrArg P.z he
    · exact (congrArg P.z he).trans hZQ.symm
  obtain ⟨hAi,hBi⟩ := mul_ne_zero_iff.mp hd.1
  have hAip : A ip d=A i d := by rw [hForm ip,hForm i,hZP]
  have hAj : A j d=0 := by rw [hForm,hZv,sub_self,mul_zero]
  have hAjp : A jp d=0 := by rw [hForm,hZv,←hZQ,sub_self,mul_zero]
  have hBip : B d ip=0 := by
    by_contra hn
    exact hii (hd.2 ip (mul_ne_zero (hAip.symm ▸ hAi) hn)).symm
  have hsum := P.row_sum d (hd.active A B)
  rw [sum_four_distinct _ hii hij hij' hipj hipj' hjj,hBip,add_zero] at hsum
  exact ⟨hAi,hAip,hAj,hAjp,hBi,hBip,hsum⟩

theorem col_equal_of_z_equal {i j : Fin 4} (hz : P.z i=P.z j) {d : J} (hd : IsActive A B d) :
    A i d=A j d := by
  obtain ⟨a,b,c,_,_,_,he⟩ := P.column_shape d hd
  rw [he i,he j,hz]

theorem block_target [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {i ip j jp : Fin 4} {d : J}
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hZP : P.z i=P.z ip) (hZQ : P.z j=P.z jp) (hZ : P.z i≠P.z j)
    (hd : Centered A B d i) :
    B d j=0∨B d jp=0 := by
  have D := P.block_of_center hii hij hij' hipj hipj' hjj hZP hZQ hZ hd
  obtain ⟨e,he⟩ := centered_exists A B hMin.1 P.n1 j
  obtain ⟨f,hf⟩ := centered_exists A B hMin.1 P.n1 jp
  have E := P.block_of_center hjj (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hii
    hZQ hZP (Ne.symm hZ) he
  have F := P.block_of_center (Ne.symm hjj) (Ne.symm hij') (Ne.symm hipj') (Ne.symm hij) (Ne.symm hipj) hii
    hZQ.symm hZP (fun hz=>hZ (hz.symm.trans hZQ.symm)) hf
  exact D.single_target hMin (P.n1.noO A B) hTriple
    (fun n hn=>⟨P.col_equal_of_z_equal hZP hn,P.col_equal_of_z_equal hZQ hn⟩)
    hii hij hij' hipj hipj' hjj E F

/-- Once both centers in a block have chosen distinct target coordinates,
every centered label agrees with its selected representative by minimality. -/
theorem target_unique [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {i ip j jp : Fin 4} {g h d : J}
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp) (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hZP : P.z i=P.z ip) (hZQ : P.z j=P.z jp) (hZ : P.z i≠P.z j)
    (G : BlockDonor A B g i ip j jp) (H : BlockDonor A B h ip i jp j)
    (hg : B g jp=0) (hh : B h j=0)
    (hd : Centered A B d i) : d=g := by
  have D := P.block_of_center hii hij hij' hipj hipj' hjj hZP hZQ hZ hd
  rcases P.block_target hMin hTriple hii hij hij' hipj hipj' hjj hZP hZQ hZ hd with he|he
  · exact False.elim (D.swapOpp.same_target_impossible hMin (P.n1.noO A B) H he hh
      hii hij' hij hipj' hipj (Ne.symm hjj))
  · exact G.atom_proportional hMin D hii hij hij' hipj hipj' hjj hg he

theorem centered_coefficient_one [SafeCharFour K] (hMin : MinimumFailure A B)
    {i : Fin 4} {g : J} (hUnique : ∀d,Centered A B d i→d=g) :
    A i g*B g i=1 := by
  have he : (A*B) i i=A i g*B g i := by
    rw [Matrix.mul_apply,Finset.sum_eq_single g]
    · intro d _ hd
      by_contra hn
      obtain ⟨j,hj⟩ := P.n1 d ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩
      have hi := hj.2 i hn
      exact hd (hUnique d (hi.symm ▸ hj))
    · simp
  rw [hMin.1,Matrix.one_apply_eq] at he
  exact he.symm

end NormalizedPlane
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.target_unique
