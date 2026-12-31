import SafeSerialFour.SafeCharFour
import SafeSerialFour.OMissingFinish
import SafeSerialFour.RowChart

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure DenseO2Shape (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (γ : K) : Prop where
  gamma_ne : γ≠0
  col : ∀ i,A i g=1
  row0 : B g 0=γ
  row1 : B g 1= -γ
  row2 : B g 2=0
  row3 : B g 3=0

namespace DenseO2Shape
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g : J} {γ : K}
variable (H : DenseO2Shape A B g γ)
include H

theorem trace_zero : (B*A) g g=0 := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,H.col,H.row0,H.row1,H.row2,H.row3]

theorem all_pair_zero [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∀ h,pairTerm (B*A) g h=0 :=
  minimum_zero_trace_active_all_pair_zero A B hMin g H.trace_zero
    ⟨0,by simp [H.col,H.row0,H.gamma_ne]⟩

theorem no_reciprocal [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∀ h,(B*A) g h*(B*A) h g=0 := by
  intro h
  have hh := H.all_pair_zero hMin h
  simpa [pairTerm,H.trace_zero] using hh

theorem inverse_inactive_missing [SafeCharFour K] (hNo : ¬SerialFlag A B)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    {d : Fin 4} (hd : f d=g) {j : Fin 4} (hj : j≠d) :
    (A.submatrix id f)⁻¹ j 2*(B.submatrix f id)⁻¹ 2 j=0 ∧
    (A.submatrix id f)⁻¹ j 3*(B.submatrix f id)⁻¹ 3 j=0 := by
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
  have hg : f (j.succAbove l)=g := by rw [hl,hd]
  constructor
  · apply inverse_inactive_of_dense_local A B hNo f hA hB 2 j l
    right
    refine ⟨0,1,2,by decide,by decide,by decide,?_,?_,?_⟩
    · change A 0 (f (j.succAbove l))*B (f (j.succAbove l)) 0≠0
      simp [hg,H.col,H.row0,H.gamma_ne]
    · change A 1 (f (j.succAbove l))*B (f (j.succAbove l)) 1≠0
      simp [hg,H.col,H.row1,H.gamma_ne]
    · exact Or.inl (by rw [hg,H.col]; exact one_ne_zero)
  · apply inverse_inactive_of_dense_local A B hNo f hA hB 3 j l
    right
    refine ⟨0,1,2,by decide,by decide,by decide,?_,?_,?_⟩
    · change A 0 (f (j.succAbove l))*B (f (j.succAbove l)) 0≠0
      simp [hg,H.col,H.row0,H.gamma_ne]
    · change A 1 (f (j.succAbove l))*B (f (j.succAbove l)) 1≠0
      simp [hg,H.col,H.row1,H.gamma_ne]
    · exact Or.inl (by rw [hg,H.col]; exact one_ne_zero)

theorem exists_principal_three [SafeCharFour K] (hMin : MinimumFailure A B) :
    ∃ h p : J, tripleTerm (B*A) g h p≠0 := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨f,hX,hY,⟨d,hd⟩⟩ := minimum_bilateral_usable A B hMin g
  let X := A.submatrix id f
  let Y := B.submatrix f id
  let C := Y*X
  have hC : C.det≠0 := by rw [Matrix.det_mul]; exact mul_ne_zero hY hX
  have hYX : C=(B*A).submatrix f f := rfl
  have hCd : C d d=0 := by rw [hYX]; simpa [Matrix.submatrix_apply,hd] using H.trace_zero
  have hPair j : C d j*C j d=0 := by
    rw [hYX]
    simpa [Matrix.submatrix_apply,hd] using H.no_reciprocal hMin (f j)
  have hCycle i j : C d i*C i j*C j d=0 := by
    by_cases hdi : d=i
    · subst i; simp [hCd]
    by_cases hdj : d=j
    · subst j; simp [hCd]
    by_cases hij : i=j
    · subst j
      calc _ = (C d i*C i d)*C i i := by ring
           _ = 0 := by rw [hPair,zero_mul]
    by_contra hh
    obtain ⟨hdi',hjd⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨hdi0,hij'⟩ := mul_ne_zero_iff.mp hdi'
    have hid : C i d=0 := (mul_eq_zero.mp (hPair i)).resolve_left hdi0
    have hdj0 : C d j=0 := (mul_eq_zero.mp (hPair j)).resolve_right hjd
    have hc : tripleTerm C d i j=0 := by
      rw [hYX]
      simpa [tripleTerm,Matrix.submatrix_apply,hd] using hn (f i) (f j)
    unfold tripleTerm at hc
    simp [hCd,hid,hdj0,hdi0,hij',hjd] at hc
  obtain ⟨r,t,hdr,hdt,hrt,hr,ht,hRow,hCol⟩ :=
    unique_neighbors_of_no_short_cycle C hC d hCd hPair hCycle
  have hCX : C*X⁻¹=Y := by
    dsimp [C]
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX),Matrix.mul_one]
  have hx : Y⁻¹*C=X := by
    dsimp [C]
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY),Matrix.one_mul]
  have hYrow (i : Fin 4) : Y d i=C d r*X⁻¹ r i := by
    rw [← congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M d i) hCX,Matrix.mul_apply]
    exact Finset.sum_eq_single r (fun j _ hj=>by rw [hRow j hj,zero_mul]) (by simp)
  have hXcol (i : Fin 4) : X i d=Y⁻¹ i t*C t d := by
    rw [← congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i d) hx,Matrix.mul_apply]
    exact Finset.sum_eq_single t (fun j _ hj=>by rw [hCol j hj,mul_zero]) (by simp)
  have hXall (i : Fin 4) : X i d=1 := by simp [X,Matrix.submatrix_apply,hd,H.col]
  have hInvT (i : Fin 4) : Y⁻¹ i t≠0 := by
    intro he
    have hh := hXcol i
    rw [hXall,he,zero_mul] at hh
    exact one_ne_zero hh
  have hYr2 : Y d 2=0 := by simp [Y,Matrix.submatrix_apply,hd,H.row2]
  have hYr3 : Y d 3=0 := by simp [Y,Matrix.submatrix_apply,hd,H.row3]
  have hr2 : X⁻¹ r 2=0 := by rw [hYrow] at hYr2; exact (mul_eq_zero.mp hYr2).resolve_left hr
  have hr3 : X⁻¹ r 3=0 := by rw [hYrow] at hYr3; exact (mul_eq_zero.mp hYr3).resolve_left hr
  obtain ⟨ht2',ht3'⟩ := H.inverse_inactive_missing (minimum_noFlag A B hMin) f hX hY hd (Ne.symm hdt)
  have ht2 : X⁻¹ t 2=0 := (mul_eq_zero.mp ht2').resolve_right (hInvT 2)
  have ht3 : X⁻¹ t 3=0 := (mul_eq_zero.mp ht3').resolve_right (hInvT 3)
  have hsum (u : Fin 4) (hu : u≠d) (hu2 : X⁻¹ u 2=0) (hu3 : X⁻¹ u 3=0) :
      X⁻¹ u 0+X⁻¹ u 1=0 := by
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M u d)
      (Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX))
    change (X⁻¹*X) u d = _ at hh
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hXall,hu2,hu3,Matrix.one_apply_ne hu] using hh
  have hrSum := hsum r (Ne.symm hdr) hr2 hr3
  have htSum := hsum t (Ne.symm hdt) ht2 ht3
  have hIX : X⁻¹.det≠0 := Matrix.det_ne_zero_of_left_inverse (Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX))
  have hr0 : X⁻¹ r 0≠0 := by
    intro he
    have hr1 : X⁻¹ r 1=0 := by simpa [he] using hrSum
    apply hIX
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro i
    fin_cases i <;> assumption
  have hdet0 : (X⁻¹).transpose.det=0 := by
    apply det_zero_of_proportional (X⁻¹).transpose (Ne.symm hrt) (X⁻¹ t 0/X⁻¹ r 0)
    intro i
    have hr1 : X⁻¹ r 1= -(X⁻¹ r 0) := by linear_combination hrSum
    have ht1 : X⁻¹ t 1= -(X⁻¹ t 0) := by linear_combination htSum
    fin_cases i
    · change X⁻¹ t 0=X⁻¹ t 0/X⁻¹ r 0*X⁻¹ r 0
      exact (div_mul_cancel₀ _ hr0).symm
    · change X⁻¹ t 1=X⁻¹ t 0/X⁻¹ r 0*X⁻¹ r 1
      rw [hr1,ht1,mul_neg,div_mul_cancel₀ _ hr0]
    · change X⁻¹ t 2=X⁻¹ t 0/X⁻¹ r 0*X⁻¹ r 2
      simp [hr2,ht2]
    · change X⁻¹ t 3=X⁻¹ t 0/X⁻¹ r 0*X⁻¹ r 3
      simp [hr3,ht3]
  rw [Matrix.det_transpose] at hdet0
  exact hIX hdet0

theorem triple_cycle_term [SafeCharFour K] (hMin : MinimumFailure A B) {h p : J}
    (hT : tripleTerm (B*A) g h p≠0) :
    ((B*A) g h≠0∧(B*A) h p≠0∧(B*A) p g≠0)∨
      ((B*A) g p≠0∧(B*A) p h≠0∧(B*A) h g≠0) := by
  have hNo := H.no_reciprocal hMin
  unfold tripleTerm at hT
  rw [H.trace_zero] at hT
  have he : (B*A) g h*(B*A) h g*(B*A) p p=0 := by rw [hNo,zero_mul] <;> ring
  have hf : (B*A) g p*(B*A) p g*(B*A) h h=0 := by rw [hNo,zero_mul] <;> ring
  have he' : (B*A) g h*(B*A) h g*(B*A) p p=0 := he
  have hh : (B*A) g h*(B*A) h p*(B*A) p g +
      (B*A) g p*(B*A) p h*(B*A) h g≠0 := by
    intro hz
    apply hT
    linear_combination hz-he-hf
  by_contra hn
  push_neg at hn
  have h1 : (B*A) g h*(B*A) h p*(B*A) p g=0 := by
    by_contra hh
    obtain ⟨h1,h3⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h1
    exact h3 (hn.1 h1 h2)
  have h2 : (B*A) g p*(B*A) p h*(B*A) h g=0 := by
    by_contra hh
    obtain ⟨h1,h3⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h1
    exact h3 (hn.2 h1 h2)
  exact hh (by rw [h1,h2,add_zero])

end DenseO2Shape
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2Shape.exists_principal_three
#print axioms SafeSerialFour.DenseO2Shape.triple_cycle_term
