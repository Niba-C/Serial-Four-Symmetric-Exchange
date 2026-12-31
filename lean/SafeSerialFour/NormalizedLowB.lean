import SafeSerialFour.SafeCharFour
import SafeSerialFour.LowBFinish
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

theorem colSpace_pairPlane [SafeCharFour K] (hMin : MinimumFailure A B) {g h : J}
    (hg : IsActive A B g) (hh : IsActive A B h)
    (hIndA : ¬∃ c : K,∀ i,A i h=c*A i g) :
    colSpace A B=pairPlane (fun i=>A i g) (fun i=>A i h) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (pairPlane_le _ _ _ (col_mem A B hg) (col_mem A B hh))
  rw [P.rankA,pairPlane_finrank _ _ (col_ne_zero_of_minimum A B hMin g) hIndA]

theorem noPure_colSpace [SafeCharFour K] (hMin : MinimumFailure A B) : NoPurePlane (colSpace A B) := by
  intro v hv i hi
  by_contra hn
  push_neg at hn
  have he : basisVec (K:=K) i=(v i)⁻¹ • v := by
    funext j
    by_cases he : j=i
    · subst j; simp [basisVec,hi]
    · simp [basisVec,he,hn j he]
  apply col_no_basisVec A B hMin P.n1 P.rankA i
  rw [he]
  exact Submodule.smul_mem _ _ hv

theorem orth_phi (phi : Fin 4→K) (hSum : ∑ i,phi i=0) (hZ : ∑i,phi i*P.z i=0) :
    ∀ n,IsActive A B n→evalRow A.transpose n phi=0 := by
  intro n hn
  obtain ⟨i,j,c,hi,hij,hc,he⟩ := P.column_shape n hn
  unfold evalRow
  simp only [Matrix.transpose_apply,he]
  calc
    _ = c*((∑ i,phi i*P.z i)-P.z j*(∑i,phi i)) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = 0 := by rw [hZ,hSum,mul_zero,sub_zero,mul_zero]

theorem lowB [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {g h : J} (hg : IsActive A B g) (hh : IsActive A B h)
    (hIndA : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hIndB : ¬∃ c : K,∀ i,B h i=c*B g i)
    (hAbsent : ¬PairViable A B g h)
    (phi : Fin 4→K) (hPhiNe : phi≠0)
    (hPhi : phi∈pairPlane (fun i=>B g i) (fun i=>B h i))
    (hSum : ∑i,phi i=0) (hZ : ∑i,phi i*P.z i=0)
    (d : J) (hd : evalRow A.transpose d phi≠0) :
    (fun i=>B d i)∈pairPlane (fun i=>B g i) (fun i=>B h i) ∧
      ¬IsActive A B d ∧ ∀ n,IsActive A B n→(B*A) d n≠0 := by
  have hC := P.colSpace_pairPlane hMin hg hh hIndA
  have hNo : NoPurePlane (pairPlane (fun i=>A i g) (fun i=>A i h)) := hC ▸ P.noPure_colSpace hMin
  exact lowB_cut A B hMin (P.n1.noO A B) hTriple hg hh hIndA hIndB
    (fun n hn=>hC ▸ col_mem A B hn) hNo hAbsent phi hPhiNe hPhi (P.orth_phi phi hSum hZ) d hd

end NormalizedPlane
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.lowB
