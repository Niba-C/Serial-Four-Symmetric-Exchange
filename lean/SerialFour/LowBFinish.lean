import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.LowBBase

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem eval_transpose_row (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (n d : J) : evalRow A.transpose n (fun i=>B d i)=(B*A) d n := by
  rw [evalRow,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-- The low row side of an absent independent active pair. Any specified
nonzero annihilator in the span of the two active rows gives the cut
implication. This exact formulation allows explicit radicals in all
finite coordinate-partition cases. -/
theorem lowB_cut [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    {g h : J} (hg : IsActive A B g) (hh : IsActive A B h)
    (hIndA : ¬∃ c : K,∀ i,A i h=c*A i g)
    (hIndB : ¬∃ c : K,∀ i,B h i=c*B g i)
    (hPlane : ∀n,IsActive A B n→(fun i=>A i n)∈pairPlane (fun i=>A i g) (fun i=>A i h))
    (hNoPure : NoPurePlane (pairPlane (fun i=>A i g) (fun i=>A i h)))
    (hAbsent : ¬PairViable A B g h)
    (phi : Fin 4→K) (hPhiNe : phi≠0)
    (hPhi : phi∈pairPlane (fun i=>B g i) (fun i=>B h i))
    (hOrth : ∀ n,IsActive A B n→evalRow A.transpose n phi=0)
    (d : J) (hd : evalRow A.transpose d phi≠0) :
    (fun i=>B d i)∈pairPlane (fun i=>B g i) (fun i=>B h i) ∧
      ¬IsActive A B d ∧ ∀n,IsActive A B n→(B*A) d n≠0 := by
  obtain ⟨S,T,hST,hInter,hSle,hTle,hSum⟩ := minimum_absent_pair_near_tight A B hMin g h hIndA hIndB
    (fun f hg hh he=>hAbsent ⟨f,he.1,he.2,hg,hh⟩)
  have hgS : g∈S := (Finset.mem_inter.mp (by rw [hInter]; simp)).1
  have hhS : h∈S := (Finset.mem_inter.mp (by rw [hInter]; simp)).1
  have hgT : g∈T := (Finset.mem_inter.mp (by rw [hInter]; simp)).2
  have hhT : h∈T := (Finset.mem_inter.mp (by rw [hInter]; simp)).2
  have hRankS : (columnBlock A S).rank=3 := by
    by_contra hn
    have hS2 : (columnBlock A S).rank=2 := by omega
    have hT3 : (rowBlock B T).rank=3 := by omega
    exact lowColumn_cut_impossible A B hMin hTrace hTriple hg hh hIndA hPlane hNoPure
      S T hST hgS hhS hgT hS2 hT3
  have hRankT : (rowBlock B T).rank=2 := by omega
  let W := pairPlane (fun i=>B g i) (fun i=>B h i)
  have hT : rowSpan B T=W :=
    pairRowSpan_eq B T hgT hhT hRankT (row_ne_zero_of_minimum A B hMin g) hIndB
  have hSrank : (rowBlock A.transpose S).rank=3 := by
    change (columnBlock A S).transpose.rank=3
    rw [Matrix.rank_transpose]
    exact hRankS
  obtain ⟨psi,hPsiNe,hPsiS⟩ := rank_three_has_kernel A.transpose S hSrank
  have hPsi : psi∈W := by
    have hAB' : B.transpose*A.transpose=1 := by rw [←Matrix.transpose_mul,hMin.1,Matrix.transpose_one]
    have hp := in_cut_colSpan B.transpose A.transpose hAB' T S (by rw [Finset.union_comm,hST]) psi hPsiS
    exact hT ▸ hp
  obtain ⟨c,hc⟩ := eval_pairPlane_kernel_line A.transpose g _ _ psi phi hPsi hPhi hPsiNe
    (hPsiS g hgS) (hOrth g hg) (Or.inl (by rw [eval_transpose_row]; exact hTrace g hg))
  have hPsiD : evalRow A.transpose d psi≠0 := by
    intro hz
    apply hd
    have he : phi=(fun i=>c*psi i) := funext hc
    rw [he,evalRow_smul,hz,mul_zero]
  have hdT : d∈T := by
    by_contra hn
    have he : d∈S∪T := by rw [hST]; simp
    exact hPsiD (hPsiS d ((Finset.mem_union.mp he).resolve_right hn))
  have hdW : (fun i=>B d i)∈W := hT ▸ row_mem_rowSpan B T hdT
  have hdIn : ¬IsActive A B d := fun ha=>hd (hOrth d ha)
  have htd := gram_trace_zero_of_inactive A B hdIn
  refine ⟨hdW,hdIn,?_⟩
  intro n hn
  by_contra hz
  have hgN : (B*A) g n≠0 :=
    (cross_nonzero_of_traced_pair (hTrace g hg) (hTrace n hn)
      (minimum_trace_pair_zero A B hMin g n (hTrace g hg) (hTrace n hn))).1
  obtain ⟨b,hb⟩ := eval_pairPlane_kernel_line A.transpose n _ _ phi (fun i=>B d i)
    hPhi hdW hPhiNe (hOrth n hn) (by rwa [eval_transpose_row])
    (Or.inl (by rw [eval_transpose_row]; exact hgN))
  have he : (B*A) d d=b*evalRow A.transpose d phi := by
    rw [←eval_transpose_row A B d d]
    have hrow : (fun i=>B d i)=(fun i=>b*phi i) := funext hb
    rw [hrow,evalRow_smul]
  rw [htd] at he
  have hb0 := (mul_eq_zero.mp he.symm).resolve_right hd
  apply row_ne_zero_of_minimum A B hMin d
  funext i
  simp [hb i,hb0]

end
end SerialFour

#print axioms SerialFour.lowB_cut
