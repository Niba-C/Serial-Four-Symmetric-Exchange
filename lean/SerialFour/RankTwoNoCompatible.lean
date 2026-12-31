import SerialFour.RankTwo
import Mathlib.Tactic.LinearCombination

open Matrix
open scoped BigOperators

namespace SerialFour
noncomputable section
variable {K J : Type*} [Field K]

private def wedge (u v : Fin 2→K) : K := u 0*v 1-u 1*v 0

private theorem wedge_trans_zero {u v w : Fin 2→K}
    (hv : ∃ i,v i≠0) (h1 : wedge u v=0) (h2 : wedge v w=0) :
    wedge u w=0 := by
  obtain ⟨i,hi⟩ := hv
  have he : v i*wedge u w=0 := by
    fin_cases i
    · change v 0*wedge u w=0
      unfold wedge at *
      linear_combination w 0*h1+u 0*h2
    · change v 1*wedge u w=0
      unfold wedge at *
      linear_combination w 1*h1+u 1*h2
  exact (mul_eq_zero.mp he).resolve_left hi

private theorem wedge_zero_antisymm {u v : Fin 2→K} (h : wedge u v=0) : wedge v u=0 := by
  unfold wedge at *
  linear_combination -h

private theorem wedge_linear_zero {u v l : Fin 2→K}
    (hv : ∃ i,v i≠0) (hW : wedge u v=0)
    (hL : l 0*v 0+l 1*v 1=0) : l 0*u 0+l 1*u 1=0 := by
  obtain ⟨i,hi⟩ := hv
  have he : v i*(l 0*u 0+l 1*u 1)=0 := by
    fin_cases i
    · change v 0*(l 0*u 0+l 1*u 1)=0
      unfold wedge at hW
      linear_combination u 0*hL-l 1*hW
    · change v 1*(l 0*u 0+l 1*u 1)=0
      unfold wedge at hW
      linear_combination u 1*hL+l 0*hW
  exact (mul_eq_zero.mp he).resolve_left hi

private theorem wedge_no_common_zero {u v w : Fin 2→K}
    (h : wedge u v≠0) (hw : ∃ i,w i≠0)
    (hu : wedge u w=0) (hv : wedge v w=0) : False := by
  obtain ⟨i,hi⟩ := hw
  have he : wedge u v*w i=0 := by
    fin_cases i
    · change wedge u v*w 0=0
      unfold wedge at *
      linear_combination v 0*hu-u 0*hv
    · change wedge u v*w 1=0
      unfold wedge at *
      linear_combination v 1*hu-u 1*hv
  exact mul_ne_zero h hi he

private theorem wedge_detA (A : Matrix (Fin 2) J K) (g h : J) :
    wedge (fun i=>A i g) (fun i=>A i h)=detA2 A g h := by
  unfold wedge detA2
  ring

private theorem wedge_detB (B : Matrix J (Fin 2) K) (g h : J) :
    wedge (B g) (B h)=detB2 B g h := rfl

/-- If a residual family has no compatible pair, its bilateral columns
are pairwise dependent or its bilateral rows are pairwise dependent. -/
theorem noCompatible2_pairwise (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (hNo : ∀ g h, ¬Compatible2 A B g h) :
    (∀ g h, IsBilateral A B g→IsBilateral A B h→detA2 A g h=0) ∨
    (∀ g h, IsBilateral A B g→IsBilateral A B h→detB2 B g h=0) := by
  classical
  by_cases hAll : ∀ g h, IsBilateral A B g→IsBilateral A B h→detA2 A g h=0
  · exact Or.inl hAll
  · right
    push_neg at hAll
    obtain ⟨g,h,hg,hh,hA⟩ := hAll
    have hB : detB2 B g h=0 := by
      by_contra hn
      exact hNo g h ⟨hA,hn⟩
    have hLine (d : J) (hd : IsBilateral A B d) : detB2 B g d=0 := by
      by_cases h1 : detA2 A g d=0
      · have h2 : detA2 A h d≠0 := by
          intro hz
          exact wedge_no_common_zero (u:=fun i=>A i g) (v:=fun i=>A i h)
            (w:=fun i=>A i d) (by rw [wedge_detA]; exact hA) hd.1
            (by rw [wedge_detA]; exact h1) (by rw [wedge_detA]; exact hz)
        have hdB : detB2 B h d=0 := by
          by_contra hn
          exact hNo h d ⟨h2,hn⟩
        rw [←wedge_detB] at hB hdB ⊢
        exact wedge_trans_zero hh.2 hB hdB
      · by_contra hn
        exact hNo g d ⟨h1,hn⟩
    intro d e hd he
    rw [←wedge_detB]
    exact wedge_trans_zero hg.2
      (wedge_zero_antisymm (by rw [wedge_detB]; exact hLine d hd))
      (by rw [wedge_detB]; exact hLine e he)

variable [Fintype J]

/-- If bilateral columns are pairwise dependent and a nonzero product is
annihilated by l on the left, then l kills every bilateral column. -/
theorem pairwise_columns_annihilated (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (l : Fin 2→K)
    (hPair : ∀g h,IsBilateral A B g→IsBilateral A B h→detA2 A g h=0)
    (hC : ∃i j,(A*B) i j≠0)
    (hL : ∀j,l 0*(A*B) 0 j+l 1*(A*B) 1 j=0) :
    ∀d,IsBilateral A B d→l 0*A 0 d+l 1*A 1 d=0 := by
  classical
  intro d hd
  obtain ⟨i,j,hij⟩ := hC
  apply wedge_linear_zero (u:=fun i=>A i d) (v:=fun i=>(A*B) i j)
    (l:=l) ⟨i,hij⟩ _ (hL j)
  change A 0 d*(A*B) 1 j-A 1 d*(A*B) 0 j=0
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hA : ∃ i,A i e≠0
  · by_cases hB : ∃ i,B e i≠0
    · have he := hPair d e hd ⟨hA,hB⟩
      unfold detA2 at he
      linear_combination B e j*he
    · push_neg at hB
      simp [hB]
  · push_neg at hA
    simp [hA]

/-- Transpose version of pairwise_columns_annihilated. -/
theorem pairwise_rows_annihilated (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (l : Fin 2→K)
    (hPair : ∀g h,IsBilateral A B g→IsBilateral A B h→detB2 B g h=0)
    (hC : ∃i j,(A*B) i j≠0)
    (hL : ∀i,(A*B) i 0*l 0+(A*B) i 1*l 1=0) :
    ∀d,IsBilateral A B d→B d 0*l 0+B d 1*l 1=0 := by
  have hP : ∀g h,IsBilateral B.transpose A.transpose g→
      IsBilateral B.transpose A.transpose h→detA2 B.transpose g h=0 := by
    intro g h hg hh
    have he := hPair g h ⟨hg.2,hg.1⟩ ⟨hh.2,hh.1⟩
    simpa [detA2,detB2,Matrix.transpose_apply,mul_comm] using he
  obtain ⟨i,j,hij⟩ := hC
  have hc : ∃i j,(B.transpose*A.transpose) i j≠0 := by
    refine ⟨j,i,?_⟩
    rw [←Matrix.transpose_mul,Matrix.transpose_apply]
    exact hij
  have hl : ∀j,l 0*(B.transpose*A.transpose) 0 j+
      l 1*(B.transpose*A.transpose) 1 j=0 := by
    intro j
    rw [←Matrix.transpose_mul,Matrix.transpose_apply,Matrix.transpose_apply]
    simpa [mul_comm] using hL j
  intro d hd
  have he := pairwise_columns_annihilated B.transpose A.transpose l hP hc hl d ⟨hd.2,hd.1⟩
  simpa [Matrix.transpose_apply,mul_comm] using he

end
end SerialFour

#print axioms SerialFour.noCompatible2_pairwise
#print axioms SerialFour.pairwise_columns_annihilated
#print axioms SerialFour.pairwise_rows_annihilated
