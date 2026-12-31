import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalNormalize

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- In a two-dimensional active column plane, active columns vanishing
at the same coordinate are proportional: otherwise their two-column
span would contain a centered witness with nonzero entry there. -/
theorem active_columns_common_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (hRank : Module.finrank K (colSpace A B)=2)
    {g h : J} (hg : IsActive A B g) (hh : IsActive A B h)
    (i : Fin 4) (hg0 : A i g=0) (hh0 : A i h=0) :
    ∃ a : K,a≠0∧∀ k,A k h=a*A k g := by
  obtain ⟨r,hr,hBr⟩ := hg
  have hProp : ∃ a : K,∀ k,A k h=a*A k g := by
    by_contra hn
    obtain ⟨s,hs⟩ : ∃ s,A r g*A s h-A s g*A r h≠0 := by
      by_contra hn'
      push_neg at hn'
      apply hn
      refine ⟨A r h/A r g,fun k=>?_⟩
      have he := sub_eq_zero.mp (hn' k)
      field_simp [hr]
      linear_combination he
    have hSpan := rank_two_vec_span (colSpace A B) hRank (col_mem A B (show IsActive A B g from ⟨r,hr,hBr⟩)) (col_mem A B hh) r s hs
    obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 i
    obtain ⟨a,b,hspan⟩ := hSpan (fun k=>A k d) (col_mem A B (hd.active A B))
    exact (mul_ne_zero_iff.mp hd.1).1 (by simp [hspan,hg0,hh0])
  obtain ⟨a,ha⟩ := hProp
  refine ⟨a,?_,ha⟩
  intro he
  obtain ⟨k,hk,_⟩ := hh
  exact hk (by simp [ha,he])

namespace RadicalPlane
variable (R : RadicalPlane A B)

theorem active_nonzero_on_radical_zero {d : J} (hd : IsActive A B d)
    {i : Fin 4} (hi : R.P.u i=0) : A i d≠0 := by
  obtain ⟨a,b,hspan⟩ := R.P.span (fun k=>A k d) (col_mem A B hd)
  have hb : b≠0 := by
    intro he
    apply R.col_not_radical d hd
    exact ⟨a,fun k=>by simp [hspan,he]⟩
  have hv : R.P.v i≠0 := (R.P.coord_nonzero i).resolve_left (not_ne_iff.mpr hi)
  simp [hspan,hi,hb,hv]

end RadicalPlane

/-- The exact support geometry forced by a zero coordinate on the
radical. Coordinates r,i,j,k are distinct; r is the only zero of the
radical, and i,j form the double zero class. -/
structure RadicalZeroShape (R : RadicalPlane A B) (r i j k : Fin 4) : Prop where
  ri : r≠i
  rj : r≠j
  rk : r≠k
  ij : i≠j
  ik : i≠k
  jk : j≠k
  wr : R.P.u r=0
  wi : R.P.u i≠0
  wj : R.P.u j≠0
  wk : R.P.u k≠0
  sameIJ : R.P.Same i j
  col_choices : ∀ d,IsActive A B d→ A r d≠0 ∧
    ((A i d=0 ∧ A j d=0 ∧ A k d≠0) ∨ (A k d=0 ∧ A i d≠0 ∧ A j d≠0))
  center_r : ∀ d,Centered A B d r→A i d=0∧A j d=0∧A k d≠0

theorem radical_zero_geometry [SafeCharFour K] (hMin : MinimumFailure A B) (hN1 : N1Frame A B)
    (R : RadicalPlane A B) (r : Fin 4) (hr : R.P.u r=0) :
    ∃ i j k,RadicalZeroShape A B R r i j k := by
  obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 r
  have hdAct := hd.active A B
  obtain ⟨i,hir,hBi⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hd.1).1 (mul_ne_zero_iff.mp hd.1).2).2
  have hAi : A i d=0 := by
    by_contra hn
    exact hir (hd.2 i (mul_ne_zero hn hBi))
  have hwi : R.P.u i≠0 := fun he=>(R.active_nonzero_on_radical_zero A B hdAct he) hAi
  have hSum := R.row_annihilates d hdAct
  obtain ⟨j,hji,hj⟩ := PairData.second_nonzero_of_zero_sum (fun l=>B d l*R.P.u l) hSum (mul_ne_zero hBi hwi)
  obtain ⟨hBj,hwj⟩ := mul_ne_zero_iff.mp hj
  have hjr : j≠r := fun he=>hwj (he.symm ▸ hr)
  have hAj : A j d=0 := by by_contra hn; exact hjr (hd.2 j (mul_ne_zero hn hBj))
  obtain ⟨k,hrk,hik,hjk⟩ := PairData.exists_fourth r i j hir.symm hjr.symm hji.symm
  have hall := four_exhaust hir.symm hjr hji hrk.symm hik.symm hjk
  -- hall has order r,i,j,k (using the generic four-exhaust lemma).
  have hSame : R.P.Same i j := by
    have hNe : (fun l=>A l d)≠0 := fun he=>(mul_ne_zero_iff.mp hd.1).1 (congrFun he r)
    exact (R.P.zero_same_iff (col_mem A B hdAct) hNe hAi).mp hAj
  have hwk : R.P.u k≠0 := by
    intro hZero
    obtain ⟨e,he⟩ := centered_exists A B hMin.1 hN1 i
    obtain ⟨q,hq⟩ := centered_col_no_dense A B hMin he
    have heAct := he.active A B
    rcases hall q with hqR|hqI|hqJ|hqK
    · exact (R.active_nonzero_on_radical_zero A B heAct hr) (hqR ▸ hq)
    · exact (mul_ne_zero_iff.mp he.1).1 (hqI ▸ hq)
    · have heJ : A j e=0 := hqJ ▸ hq
      exact (mul_ne_zero_iff.mp he.1).1
        (R.P.zero_on_same (col_mem A B heAct) (R.P.same_symm.mp hSame) heJ)
    · exact (R.active_nonzero_on_radical_zero A B heAct hZero) (hqK ▸ hq)
  have choices (e : J) (he : IsActive A B e) : A r e≠0 ∧
      ((A i e=0∧A j e=0∧A k e≠0)∨(A k e=0∧A i e≠0∧A j e≠0)) := by
    have heR := R.active_nonzero_on_radical_zero A B he hr
    obtain ⟨c,hc⟩ := hN1 e he
    obtain ⟨q,hq⟩ := centered_col_no_dense A B hMin hc
    have noOnly : ¬(A i e=0∧A j e=0∧A k e=0) := by
      rintro ⟨hi,hj,hk⟩
      have hcr : c=r := by
        rcases hall c with he|he|he|he
        · exact he
        · exact False.elim ((mul_ne_zero_iff.mp hc.1).1 (he.symm ▸ hi))
        · exact False.elim ((mul_ne_zero_iff.mp hc.1).1 (he.symm ▸ hj))
        · exact False.elim ((mul_ne_zero_iff.mp hc.1).1 (he.symm ▸ hk))
      subst c
      obtain ⟨l,hl,hNZ⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hc.1).1 (mul_ne_zero_iff.mp hc.1).2).1
      rcases hall l with hh|hh|hh|hh
      · exact hl hh
      · exact hNZ (hh.symm ▸ hi)
      · exact hNZ (hh.symm ▸ hj)
      · exact hNZ (hh.symm ▸ hk)
    refine ⟨heR,?_⟩
    by_cases hi : A i e=0
    · have hj := R.P.zero_on_same (col_mem A B he) hSame hi
      exact Or.inl ⟨hi,hj,fun hk=>noOnly ⟨hi,hj,hk⟩⟩
    · have hj : A j e≠0 := fun hh=>hi (R.P.zero_on_same (col_mem A B he) (R.P.same_symm.mp hSame) hh)
      have hk : A k e=0 := by
        rcases hall q with hh|hh|hh|hh
        · exact False.elim (heR (hh ▸ hq))
        · exact False.elim (hi (hh ▸ hq))
        · exact False.elim (hj (hh ▸ hq))
        · exact hh ▸ hq
      exact Or.inr ⟨hk,hi,hj⟩
  refine ⟨i,j,k,⟨hir.symm,hjr.symm,hrk,hji.symm,hik,hjk,hr,hwi,hwj,hwk,hSame,choices,?_⟩⟩
  intro e he
  rcases (choices e (he.active A B)).2 with hh|hh
  · exact hh
  · obtain ⟨hk,hi,hj⟩ := hh
    have hBi : B e i=0 := by by_contra hn; exact hir (he.2 i (mul_ne_zero hi hn))
    have hBj : B e j=0 := by by_contra hn; exact hjr (he.2 j (mul_ne_zero hj hn))
    have hB : B e k=0 := by
      have hAnn := R.row_annihilates e (he.active A B)
      rw [Finset.sum_eq_single k] at hAnn
      · exact (mul_eq_zero.mp hAnn).resolve_right hwk
      · intro l _ hl
        rcases hall l with he|he|he|he
        · rw [he,hr,mul_zero]
        · rw [he,hBi,zero_mul]
        · rw [he,hBj,zero_mul]
        · exact False.elim (hl he)
      · simp
    obtain ⟨l,hl,hNZ⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp he.1).1 (mul_ne_zero_iff.mp he.1).2).2
    rcases hall l with hh|hh|hh|hh
    · exact False.elim (hl hh)
    · exact False.elim (hNZ (hh.symm ▸ hBi))
    · exact False.elim (hNZ (hh.symm ▸ hBj))
    · exact False.elim (hNZ (hh.symm ▸ hB))

#print axioms active_columns_common_zero
#print axioms radical_zero_geometry
end
end SafeSerialFour.FinalRanks
