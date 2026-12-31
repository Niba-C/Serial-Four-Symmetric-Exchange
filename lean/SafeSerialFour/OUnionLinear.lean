import SafeSerialFour.LocalEndpoint

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

/-- A nonsingular four-by-four matrix with zero diagonal at g, no two-cycle
and no three-cycle through g has exactly one outgoing and incoming neighbor. -/
theorem unique_neighbors_of_no_short_cycle (C : Matrix (Fin 4) (Fin 4) K)
    (hdet : C.det≠0) (g : Fin 4) (hg : C g g=0)
    (hPair : ∀ i,C g i*C i g=0)
    (hCycle : ∀ i j,C g i*C i j*C j g=0) :
    ∃ r t : Fin 4, g≠r ∧ g≠t ∧ r≠t ∧ C g r≠0 ∧ C t g≠0 ∧
      (∀ i≠r,C g i=0) ∧ (∀ i≠t,C i g=0) := by
  obtain ⟨r,hr⟩ : ∃ r,C g r≠0 := by
    by_contra hn
    push_neg at hn
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero g hn)
  obtain ⟨t,ht⟩ : ∃ t,C t g≠0 := by
    by_contra hn
    push_neg at hn
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero g hn)
  have hgr : g≠r := fun h=>hr (h ▸ hg)
  have hgt : g≠t := fun h=>ht (h ▸ hg)
  have hrt : r≠t := fun h=>mul_ne_zero hr ht (h ▸ hPair r)
  have hRow (u : Fin 4) (hu : u≠r) : C g u=0 := by
    by_contra hgu
    have hgu' : u≠g := fun hh=>hgu (hh.symm ▸ hg)
    have hut : u≠t := fun hh=>mul_ne_zero hgu ht (hh ▸ hPair u)
    have hall := four_exhaust hgr (Ne.symm hgt) (Ne.symm hrt) hgu' hu (Ne.symm hut)
    have hcolg : ∀ i≠t,C i g=0 := by
      intro i hi
      rcases hall i with hh|hh|hh|hh
      · exact hh.symm ▸ hg
      · exact hh.symm ▸ (mul_eq_zero.mp (hPair r)).resolve_left hr
      · exact False.elim (hi hh)
      · exact hh.symm ▸ (mul_eq_zero.mp (hPair u)).resolve_left hgu
    have hcolt : ∀ i≠t,C i t=0 := by
      intro i hi
      rcases hall i with hh|hh|hh|hh
      · exact hh.symm ▸ (mul_eq_zero.mp (hPair t)).resolve_right ht
      · exact hh.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp (hCycle r t)).resolve_right ht)).resolve_left hr
      · exact False.elim (hi hh)
      · exact hh.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp (hCycle u t)).resolve_right ht)).resolve_left hgu
    apply hdet
    apply det_zero_of_proportional C (Ne.symm hgt) (C t t/C t g)
    intro i
    by_cases hi : i=t
    · subst i
      exact (div_mul_cancel₀ _ ht).symm
    · rw [hcolt i hi,hcolg i hi,mul_zero]
  have hCol (u : Fin 4) (hu : u≠t) : C u g=0 := by
    by_contra hug
    have hug' : u≠g := fun hh=>hug (hh.symm ▸ hg)
    have hur : u≠r := fun hh=>mul_ne_zero hr hug (hh ▸ hPair u)
    have hall := four_exhaust hgt (Ne.symm hgr) hrt hug' hu (Ne.symm hur)
    have hrowg : ∀ i≠r,C g i=0 := hRow
    have hrowr : ∀ i≠r,C r i=0 := by
      intro i hi
      rcases hall i with hh|hh|hh|hh
      · exact hh.symm ▸ (mul_eq_zero.mp (hPair r)).resolve_left hr
      · exact hh.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp (hCycle r t)).resolve_right ht)).resolve_left hr
      · exact False.elim (hi hh)
      · exact hh.symm ▸ (mul_eq_zero.mp ((mul_eq_zero.mp (hCycle r u)).resolve_right hug)).resolve_left hr
    have hz : C.transpose.det = 0 := by
      apply det_zero_of_proportional C.transpose (Ne.symm hgr) (C r r/C g r)
      intro i
      change C r i = (C r r/C g r)*C g i
      by_cases hi : i=r
      · subst i
        exact (div_mul_cancel₀ _ hr).symm
      · rw [hrowr i hi,hrowg i hi,mul_zero]
    exact hdet (by simpa using hz)
  exact ⟨r,t,hgr,hgt,hrt,hr,ht,hRow,hCol⟩

theorem principal_triple_zero_of_inverse_diag_zero (C : Matrix (Fin 4) (Fin 4) K)
    (hdet : C.det≠0) {g r t : Fin 4} (hgr : g≠r) (hgt : g≠t) (hrt : r≠t)
    (hInv : ∀ i≠g,C⁻¹ i i=0) :
    (C.submatrix ![g,r,t] ![g,r,t]).det=0 := by
  obtain ⟨u,hgu,hru,htu⟩ := PairData.exists_fourth g r t hgr hgt hrt
  have hcomp : (C.submatrix u.succAbove u.succAbove).det=0 := by
    by_contra hn
    exact (inverse_entry_ne_zero_iff C hdet u u).mpr hn (hInv u (Ne.symm hgu))
  obtain ⟨g',hg'⟩ := Fin.exists_succAbove_eq hgu
  obtain ⟨r',hr'⟩ := Fin.exists_succAbove_eq hru
  obtain ⟨t',ht'⟩ := Fin.exists_succAbove_eq htu
  obtain ⟨e,he0,he1,he2⟩ := exists_perm_three g' r' t'
    (fun h=>hgr (hg'.symm.trans ((congrArg u.succAbove h).trans hr')))
    (fun h=>hgt (hg'.symm.trans ((congrArg u.succAbove h).trans ht')))
    (fun h=>hrt (hr'.symm.trans ((congrArg u.succAbove h).trans ht')))
  have hh : (C.submatrix u.succAbove u.succAbove).submatrix e e =
      C.submatrix ![g,r,t] ![g,r,t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply,he0,he1,he2,hg',hr',ht']
  rw [←hh,Matrix.det_submatrix_equiv_self,hcomp]

theorem no_short_three_cycle_of_inverse (C : Matrix (Fin 4) (Fin 4) K)
    (hdet : C.det≠0) (g : Fin 4) (hg : C g g=0)
    (hPair : ∀ i,C g i*C i g=0)
    (hInv : ∀ i≠g,C⁻¹ i i=0) :
    ∀ r t,C g r*C r t*C t g=0 := by
  intro r t
  by_cases hgr : g=r
  · subst r; simp [hg]
  by_cases hgt : g=t
  · subst t; simp [hg]
  by_cases hrt : r=t
  · subst t
    calc
      _ = (C g r*C r g)*C r r := by ring
      _ = 0 := by rw [hPair,zero_mul]
  by_contra hn
  obtain ⟨hh,ht⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hr,hrt'⟩ := mul_ne_zero_iff.mp hh
  have hrg : C r g=0 := (mul_eq_zero.mp (hPair r)).resolve_left hr
  have hgt' : C g t=0 := (mul_eq_zero.mp (hPair t)).resolve_right ht
  have hh' := principal_triple_zero_of_inverse_diag_zero C hdet hgr hgt hrt hInv
  rw [Matrix.det_fin_three] at hh'
  simp [Matrix.submatrix_apply,hg,hrg,hgt'] at hh'
  rcases hh' with (h|h)|h
  · exact hr h
  · exact hrt' h
  · exact ht h

/-- The inverse-matrix contradiction for an O donor with three active
coordinates and union of supports all four. -/
theorem dense_union_O_impossible (X Y : Matrix (Fin 4) (Fin 4) K)
    (hX : X.det≠0) (hY : Y.det≠0) (g : Fin 4)
    (hg : (Y*X) g g=0)
    (hPair : ∀ i,(Y*X) g i*(Y*X) i g=0)
    (hInv : ∀ j≠g,∀ i,X⁻¹ j i*Y⁻¹ i j=0)
    (hUnion : ∀ i,X i g≠0∨Y g i≠0)
    {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : X a g*Y g a≠0) (hb : X b g*Y g b≠0) (hc : X c g*Y g c≠0) : False := by
  let C := Y*X
  have hC : C.det≠0 := by rw [Matrix.det_mul]; exact mul_ne_zero hY hX
  have hInvC : ∀ j≠g,C⁻¹ j j=0 := by
    intro j hj
    rw [Matrix.mul_inv_rev,Matrix.mul_apply]
    exact Fintype.sum_eq_zero _ (hInv j hj)
  obtain ⟨r,t,hgr,hgt,hrt,hr,ht,hRow,hCol⟩ :=
    unique_neighbors_of_no_short_cycle C hC g hg hPair
      (no_short_three_cycle_of_inverse C hC g hg hPair hInvC)
  have hy : C*X⁻¹=Y := by
    dsimp [C]
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX),Matrix.mul_one]
  have hYrow (i : Fin 4) : Y g i=C g r*X⁻¹ r i := by
    rw [← congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M g i) hy,Matrix.mul_apply]
    exact Finset.sum_eq_single r (fun j _ hj=>by rw [hRow j hj,zero_mul]) (by simp)
  have hyInv (i : Fin 4) (hi : Y g i≠0) : Y⁻¹ i r=0 := by
    have hxi : X⁻¹ r i≠0 := by rw [hYrow i] at hi; exact (mul_ne_zero_iff.mp hi).2
    exact (mul_eq_zero.mp (hInv r (Ne.symm hgr) i)).resolve_left hxi
  obtain ⟨k,hak,hbk,hck⟩ := PairData.exists_fourth a b c hab hac hbc
  have hall := four_exhaust hab (Ne.symm hac) (Ne.symm hbc) (Ne.symm hak) (Ne.symm hbk) hck
  have hzero (i : Fin 4) (hi : i≠k) : Y⁻¹ i r=0 := by
    rcases hall i with h|h|h|h
    · exact hyInv i (by simpa [h] using (mul_ne_zero_iff.mp ha).2)
    · exact hyInv i (by simpa [h] using (mul_ne_zero_iff.mp hb).2)
    · exact hyInv i (by simpa [h] using (mul_ne_zero_iff.mp hc).2)
    · exact False.elim (hi h)
  have hYk : Y⁻¹ k r≠0 := by
    intro hz
    have hh : Y⁻¹.det≠0 := Matrix.det_ne_zero_of_left_inverse
      (Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY))
    apply hh
    apply Matrix.det_eq_zero_of_column_eq_zero r
    intro i
    by_cases hi : i=k
    · exact hi.symm ▸ hz
    · exact hzero i hi
  have hYgk : Y g k=0 := by
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M g r)
      (Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY))
    change (Y*Y⁻¹) g r = _ at he
    rw [Matrix.mul_apply] at he
    have hh : (∑ i, Y g i*Y⁻¹ i r) = Y g k*Y⁻¹ k r :=
      Finset.sum_eq_single k (fun i _ hi=>by rw [hzero i hi,mul_zero]) (by simp)
    rw [hh,Matrix.one_apply_ne hgr] at he
    exact (mul_eq_zero.mp he).resolve_right hYk
  have hXall : ∀ i,X i g≠0 := by
    intro i
    rcases hall i with h|h|h|h
    · exact h.symm ▸ (mul_ne_zero_iff.mp ha).1
    · exact h.symm ▸ (mul_ne_zero_iff.mp hb).1
    · exact h.symm ▸ (mul_ne_zero_iff.mp hc).1
    · exact h.symm ▸ ((hUnion k).resolve_right (not_not_intro hYgk))
  have hx : Y⁻¹*C=X := by
    dsimp [C]
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY),Matrix.one_mul]
  have hXcol (i : Fin 4) : X i g=Y⁻¹ i t*C t g := by
    rw [← congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i g) hx,Matrix.mul_apply]
    exact Finset.sum_eq_single t (fun j _ hj=>by rw [hCol j hj,mul_zero]) (by simp)
  have hxInv : ∀ i,X⁻¹ t i=0 := by
    intro i
    have hh := hXall i
    rw [hXcol i] at hh
    exact (mul_eq_zero.mp (hInv t (Ne.symm hgt) i)).resolve_right (mul_ne_zero_iff.mp hh).1
  have hXi : X⁻¹.det≠0 := Matrix.det_ne_zero_of_left_inverse
    (Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX))
  exact hXi (Matrix.det_eq_zero_of_row_eq_zero t hxInv)

end
end SafeSerialFour

#print axioms SafeSerialFour.unique_neighbors_of_no_short_cycle
#print axioms SafeSerialFour.dense_union_O_impossible
