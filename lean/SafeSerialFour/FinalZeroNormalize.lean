import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalZeroGeometry

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure ZeroModel : Prop where
  N1 : N1Frame A B
  col_shape : ∀ d,IsActive A B d → ∃ c : K,c≠0∧
    ((A 0 d=c ∧ A 1 d=c ∧ A 2 d=c ∧ A 3 d=0) ∨
     (A 0 d=c ∧ A 1 d=0 ∧ A 2 d=0 ∧ A 3 d=c))
  row_relation : ∀ d,IsActive A B d → B d 1+B d 2=B d 3

/-- A radical with a zero coordinate can be charted into the literal
four-coordinate zero-radical model. Only the two column directions and
active row relation are retained; no atom coefficients are normalized
in the actual AB identity. -/
theorem zero_model_of_radical_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (R : RadicalPlane A B)
    (r i j k : Fin 4) (Z : RadicalZeroShape A B R r i j k) :
    ∃ e : Equiv.Perm (Fin 4),∃ w : Fin 4→K,(∀ a,w a≠0)∧
      ZeroModel (chartA A e w) (chartB B e w) := by
  obtain ⟨g,hg⟩ := centered_exists A B hMin.1 hN1 i
  obtain ⟨h,hh⟩ := centered_exists A B hMin.1 hN1 r
  have hgAct := hg.active A B
  have hhAct := hh.active A B
  obtain ⟨hgR,hgShape⟩ := Z.col_choices g hgAct
  have hgShape' : A k g=0∧A i g≠0∧A j g≠0 := by
    rcases hgShape with he|he
    · exact False.elim ((mul_ne_zero_iff.mp hg.1).1 he.1)
    · exact he
  obtain ⟨hgK,hgI,hgJ⟩ := hgShape'
  obtain ⟨hhI,hhJ,hhK⟩ := Z.center_r h hh
  have hhR := (mul_ne_zero_iff.mp hh.1).1
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four r i j k Z.ri Z.rj Z.rk Z.ij Z.ik Z.jk
  let w : Fin 4→K := ![(A r g)⁻¹,(A i g)⁻¹,(A j g)⁻¹,A r h/(A r g*A k h)]
  have hw : ∀ a,w a≠0 := by
    intro a
    fin_cases a <;> simp [w,hgR,hgI,hgJ,hhR,hhK]
  let A' := chartA A e w
  let B' := chartB B e w
  let c := A r h/A r g
  have hc : c≠0 := div_ne_zero hhR hgR
  have hg0 : A' 0 g=1 := by simp [A',w,he0,hgR]
  have hg1 : A' 1 g=1 := by simp [A',w,he1,hgI]
  have hg2 : A' 2 g=1 := by simp [A',w,he2,hgJ]
  have hg3 : A' 3 g=0 := by simp [A',w,he3,hgK]
  have hh0 : A' 0 h=c := by simp [A',w,he0,c,div_eq_mul_inv,mul_comm]
  have hh1 : A' 1 h=0 := by simp [A',w,he1,hhI]
  have hh2 : A' 2 h=0 := by simp [A',w,he2,hhJ]
  have hh3 : A' 3 h=c := by
    simp only [A',chartA_apply,he3]
    change (A r h/(A r g*A k h))*A k h=A r h/A r g
    field_simp [hhK,hgR]
  have hChartGram : B'*A'=B*A := chart_gram A B e w hw
  have hChartSpan (d h : J) (a : K) (hs : ∀ k,A k d=a*A k h) :
      ∀ i,A' i d=a*A' i h := by
    intro i
    simp only [A',chartA_apply]
    rw [hs]
    ring
  refine ⟨e,w,hw,⟨chart_N1 A B e w hw hN1,?_,?_⟩⟩
  · intro d hd'
    have hd := (chart_active_iff A B e w hw d).mp hd'
    rcases (Z.col_choices d hd).2 with he|he
    · obtain ⟨a,ha,hspan⟩ := active_columns_common_zero A B hMin hN1 R.rankA hhAct hd i hhI he.1
      have hChart := hChartSpan d h a hspan
      refine ⟨a*c,mul_ne_zero ha hc,Or.inr ⟨?_,?_,?_,?_⟩⟩
      · change A' 0 d=a*c; rw [hChart 0,hh0]
      · change A' 1 d=0; rw [hChart 1,hh1,mul_zero]
      · change A' 2 d=0; rw [hChart 2,hh2,mul_zero]
      · change A' 3 d=a*c; rw [hChart 3,hh3]
    · obtain ⟨a,ha,hspan⟩ := active_columns_common_zero A B hMin hN1 R.rankA hgAct hd k hgK he.1
      have hChart := hChartSpan d g a hspan
      refine ⟨a,ha,Or.inl ⟨?_,?_,?_,?_⟩⟩
      · change A' 0 d=a; rw [hChart 0,hg0,mul_one]
      · change A' 1 d=a; rw [hChart 1,hg1,mul_one]
      · change A' 2 d=a; rw [hChart 2,hg2,mul_one]
      · change A' 3 d=0; rw [hChart 3,hg3,mul_zero]
  · intro d hd'
    have hd := (chart_active_iff A B e w hw d).mp hd'
    have hMinor : A i g*A k h-A k g*A i h≠0 := by simp [hgK,hhI,hgI,hhK]
    obtain ⟨a,b,hRad⟩ := rank_two_vec_span (colSpace A B) R.rankA
      (col_mem A B hgAct) (col_mem A B hhAct) i k hMinor R.P.u R.P.hu
    have ha : a≠0 := by
      intro he
      exact Z.wi (by simp [hRad,he,hhI])
    have hAnn := R.row_annihilates d hd
    have heAnn : a*(B*A) d g+b*(B*A) d h=0 := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      calc
        _ = ∑ l : Fin 4,B d l*R.P.u l := by
          apply Finset.sum_congr rfl
          intro l _
          rw [hRad]
          ring
        _ = 0 := hAnn
    rw [←hChartGram] at heAnn
    simp only [Matrix.mul_apply,Fin.sum_univ_four] at heAnn
    rw [hg0,hg1,hg2,hg3,hh0,hh1,hh2,hh3] at heAnn
    simp only [mul_one,mul_zero,zero_add,add_zero] at heAnn
    have heR := hRad r
    rw [Z.wr] at heR
    have hab : a+b*c=0 := by
      apply mul_right_cancel₀ hgR
      rw [zero_mul]
      dsimp [c]
      field_simp [hgR]
      linear_combination -heR
    have hRel : B' d 1+B' d 2=B' d 3 := by
      apply mul_left_cancel₀ ha
      linear_combination heAnn-(B' d 0+B' d 3)*hab
    exact hRel

#print axioms zero_model_of_radical_zero
end
end SafeSerialFour.FinalRanks
