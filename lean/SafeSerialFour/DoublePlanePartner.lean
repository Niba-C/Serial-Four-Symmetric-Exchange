import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoublePlaneGrid

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
open Classical
variable {K J:Type} [Field K] [Fintype J] [DecidableEq J]

/-- For a two-supported centered donor, its nonzero Gram partners
cannot have either factor nonzero at the center. -/
theorem partner_center_row_zero [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) {i j k l:Fin 4}
    (hik:i≠k) (hil:i≠l) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g d:J} (hg:Centered A B g i)
    (hA:TwoSupport (fun r=>A r g) i j)
    (hT:pairTerm (B*A) g d≠0) : B d i=0 := by
  by_contra hn
  obtain ⟨r,H⟩:=center_column_partner A B hMin hg.1 hT hn
  by_cases hk:k=r
  · have hl:l≠r:=fun he=>hkl (hk.trans he.symm)
    exact (H.gRest l hil.symm hl).1 (hA.zero l hil.symm hjl.symm)
  · exact (H.gRest k hik.symm hk).1 (hA.zero k hik.symm hjk.symm)

theorem partner_center_col_zero [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) {i j k l:Fin 4}
    (hik:i≠k) (hil:i≠l) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l)
    {g d:J} (hg:Centered A B g i)
    (hB:TwoSupport (fun r=>B g r) i j)
    (hT:pairTerm (B*A) g d≠0) : A i d=0 := by
  by_contra hn
  obtain ⟨r,H⟩:=center_row_partner A B hMin hg.1 hT hn
  by_cases hk:k=r
  · have hl:l≠r:=fun he=>hkl (hk.trans he.symm)
    exact (H.gRest l hil.symm hl).1 (hB.zero l hil.symm hjl.symm)
  · exact (H.gRest k hik.symm hk).1 (hB.zero k hik.symm hjk.symm)

theorem exists_nonzero_partner [SafeCharFour K]
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (hMin:MinimumFailure A B) (hN1:N1Frame A B)
    {g:J} (hg:IsActive A B g) :
    ∃d,¬IsActive A B d∧pairTerm (B*A) g d≠0 := by
  have hs:=gram_pairTerm_sum A B hMin.1 g
  have hh:∃d,pairTerm (B*A) g d≠0:=by
    by_contra h
    push_neg at h
    have he: (3:K)*(B*A) g g=0:=by simpa [h] using hs.symm
    exact mul_ne_zero SafeCharFour.three_ne (hN1.noO A B g hg) he
  obtain ⟨d,hd⟩:=hh
  exact ⟨d,fun ha=>hd (minimum_trace_pair_zero A B hMin g d (hN1.noO A B g hg) (hN1.noO A B d ha)),hd⟩

structure PureSupport (x:Fin 4→K) (i:Fin 4) : Prop where
  nz:x i≠0
  zero:∀ r,r≠i→x r=0

namespace DoubleGrid
variable {A:Matrix (Fin 4) J K} {B:Matrix J (Fin 4) K} (D:DoubleGrid A B)

def reverse : DoubleGrid A B :=
  ⟨D.l,D.k,D.j,D.i,D.kl.symm,D.jl.symm,D.il.symm,D.jk.symm,D.ik.symm,D.ij.symm,
    D.q,D.p,D.h,D.g,D.ql,D.pk,D.hj,D.gi,D.qA,D.pA,D.hA,D.gA,D.qB,D.pB,D.hB,D.gB⟩

/-- A Gram partner of the j-centered donor is necessarily pure with
column at l and row at i: crossing at i or l would otherwise violate
the actual senior support theorem for another centered grid donor. -/
theorem partner_at_j [SafeCharFour K] (hMin:MinimumFailure A B) (hN1:N1Frame A B) :
    ∃d, PureSupport (fun r=>A r d) D.l ∧ PureSupport (fun r=>B d r) D.i := by
  obtain ⟨d,hdIn,hT⟩:=exists_nonzero_partner A B hMin hN1 (D.hj.active A B)
  have htr:=gram_trace_zero_of_inactive A B hdIn
  have hdBj:=partner_center_row_zero A B hMin D.jk D.jl D.ik D.il D.kl D.hj D.hA hT
  have hdAj:=partner_center_col_zero A B hMin D.ij.symm D.jk D.il.symm D.kl.symm D.ik D.hj D.hB hT
  have hCross:(B*A) D.h d≠0∧(B*A) d D.h≠0:=by
    simpa [pairTerm,htr,mul_ne_zero_iff] using hT
  have hdAl:A D.l d≠0:=by
    have hp:=hCross.1
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,
      D.hB.zero D.i D.ij D.il,D.hB.zero D.k D.jk.symm D.kl,hdAj] at hp
    simpa [D.hB.nzJ] using hp
  have hdBi:B d D.i≠0:=by
    have hp:=hCross.2
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,
      D.hA.zero D.k D.jk.symm D.ik.symm,D.hA.zero D.l D.jl.symm D.il.symm,hdBj] at hp
    simpa [D.hA.nzJ] using hp
  have hdAi: A D.i d=0:=(mul_eq_zero.mp (no_active_prod A B hdIn D.i)).resolve_right hdBi
  have hdBl: B d D.l=0:=(mul_eq_zero.mp (no_active_prod A B hdIn D.l)).resolve_left hdAl
  have hTg:pairTerm (B*A) D.g d=0:=by
    by_contra hn
    exact hdBi (partner_center_row_zero A B hMin D.ik D.il D.jk D.jl D.kl D.gi D.gA hn)
  have hTq:pairTerm (B*A) D.q d=0:=by
    by_contra hn
    exact hdAl (partner_center_col_zero A B hMin D.il.symm D.kl.symm D.ij.symm D.jk D.ik D.ql D.qB hn)
  have hgd:(B*A) d D.g≠0:=by
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,hdBj,
      D.gA.zero D.k D.ik.symm D.jk.symm,D.gA.zero D.l D.il.symm D.jl.symm]
    simp [hdBi,D.gA.nzI]
  have hdq:(B*A) D.q d≠0:=by
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,hdAj,
      D.qB.zero D.i D.il D.ij,D.qB.zero D.k D.kl D.jk.symm]
    simp [hdAl,D.qB.nzI]
  have hz1:(B*A) D.g d=0:=by
    have he:=hTg
    simp [pairTerm,htr,hgd] at he
    exact he
  have hz2:(B*A) d D.q=0:=by
    have he:=hTq
    simp [pairTerm,htr,hdq] at he
    exact he
  have hdAk:A D.k d=0:=by
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,hdAi,
      D.gB.zero D.j D.ij.symm D.jk,D.gB.zero D.l D.il.symm D.kl.symm] at hz1
    simpa [D.gB.nzJ] using hz1
  have hdBk:B d D.k=0:=by
    rw [Matrix.mul_apply,sum_four_distinct _ D.ij D.ik D.il D.jk D.jl D.kl,hdBl,
      D.qA.zero D.i D.il D.ik,D.qA.zero D.j D.jl D.jk] at hz2
    simpa [D.qA.nzJ] using hz2
  have hall:=four_exhaust D.ij D.ik.symm D.jk.symm D.il.symm D.jl.symm D.kl
  refine ⟨d,⟨hdAl,fun r hr=>?_⟩,⟨hdBi,fun r hr=>?_⟩⟩
  · rcases hall r with he|he|he|he
    · exact he.symm ▸ hdAi
    · exact he.symm ▸ hdAj
    · exact he.symm ▸ hdAk
    · exact False.elim (hr he)
  · rcases hall r with he|he|he|he
    · exact False.elim (hr he)
    · exact he.symm ▸ hdBj
    · exact he.symm ▸ hdBk
    · exact he.symm ▸ hdBl

end DoubleGrid
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.DoubleGrid.partner_at_j
