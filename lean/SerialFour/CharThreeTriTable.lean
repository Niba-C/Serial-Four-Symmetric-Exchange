import SerialFour.CharThreeTriOracle

namespace SerialFour.CharThree
noncomputable section
variable {K : Type*} [Field K]

inductive CrossSurvivor (lam x y u v x' y' u' v' : K) : Prop
  | pq (hx : x=lam) (hy : y=0) (hu : u=0) (hv : v=1)
      (hx' : x'=0) (hy' : y'=1) (hu' : u'=lam⁻¹) (hv' : v'=0)
  | qp (hx : x=0) (hy : y=1) (hu : u=lam⁻¹) (hv : v=0)
      (hx' : x'=lam) (hy' : y'=0) (hu' : u'=0) (hv' : v'=1)

theorem eq_lambda_of_sub_inv {lam x : K} (hl : lam≠0) (h : 1-lam⁻¹*x=0) :
    x=lam := by
  apply mul_left_cancel₀ (inv_ne_zero hl)
  rw [inv_mul_cancel₀ hl]
  linear_combination -h

theorem one_sub_inv_ne {lam : K} (hl : lam≠0) (hl1 : lam≠1) :
    1-lam⁻¹≠0 := by
  intro h
  apply hl1
  have hh : lam⁻¹=1 := by linear_combination -h
  have he := mul_inv_cancel₀ hl
  rw [hh,mul_one] at he
  exact he

theorem cross_table {lam x y u v x' y' u' v' : K}
    (hl : lam≠0) (hl1 : lam≠1)
    (h : TriType lam x y u v) (h' : TriType lam x' y' u' v')
    (O : CrossOracle lam x y u v x' y' u' v') :
    CrossSurvivor lam x y u v x' y' u' v' := by
  have hinv : lam⁻¹≠0 := inv_ne_zero hl
  have hR : 1+(0-1)*lam⁻¹≠0 := by
    have hh : 1+(0-1)*lam⁻¹=1-lam⁻¹ := by ring
    rw [hh]
    exact one_sub_inv_ne hl hl1
  cases h with
  | p hy hu hv =>
    cases h' with
    | p hy' hu' hv' =>
      have H : TwoShape 1 1 1 (-x') := by
        simpa [hy,hu,hv,hy',hu',hv'] using O.lastShape
      exact False.elim (one_ne_zero (H.col_dense one_ne_zero one_ne_zero).1)
    | q hx' hy' hu' hv' =>
      have H : TwoShape (1-lam⁻¹*x) 0 1 1 := by
        simpa [hy,hu,hv,hx',hy',hu',hv'] using O.lastShape
      exact CrossSurvivor.pq (eq_lambda_of_sub_inv hl (H.row_dense one_ne_zero one_ne_zero).1)
        hy hu hv hx' hy' hu' hv'
    | r hx' hy' hu' hv' =>
      have H : TwoShape (-x*lam⁻¹) (1-x*lam⁻¹) 1 1 := by
        simpa [hy,hu,hv,hx',hy',hu',hv',neg_mul] using O.firstShape
      have hz := H.row_dense one_ne_zero one_ne_zero
      have hh : x=0 := neg_eq_zero.mp ((mul_eq_zero.mp hz.1).resolve_right hinv)
      apply False.elim
      exact (one_ne_zero : (1:K) ≠ 0) (by simpa [hh] using hz.2)
    | s hx' hy' hy1' hu' hv' =>
      have H : TwoShape 1 (-(y'-1)⁻¹) 1 y' := by
        simpa [hy,hu,hv,hx',hu',hv'] using O.lastShape
      exact False.elim (one_ne_zero
        (H.col_dense one_ne_zero (neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hy1')))).1)
  | q hx hy hu hv =>
    cases h' with
    | p hy' hu' hv' =>
      have H : TwoShape 1 1 (1-x'*lam⁻¹) 0 := by
        simpa [hx,hy,hu,hv,hy',hu',hv'] using O.lastShape
      have hh := (H.col_dense one_ne_zero one_ne_zero).1
      rw [mul_comm x'] at hh
      exact CrossSurvivor.qp hx hy hu hv (eq_lambda_of_sub_inv hl hh) hy' hu' hv'
    | q hx' hy' hu' hv' =>
      have hz := O.lastComp0 (by simp [hy,hv])
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
    | r hx' hy' hu' hv' =>
      have hz := O.lastComp0 (by simp [hy,hv])
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
    | s hx' hy' hy1' hu' hv' =>
      have hz := O.lastComp0 (by simp [hy,hv])
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
  | r hx hy hu hv =>
    cases h' with
    | p hy' hu' hv' =>
      have H : TwoShape 1 1 (1-x'*lam⁻¹) (-(x'*lam⁻¹)) := by
        simpa [hx,hy,hu,hv,hy',hu',hv'] using O.lastShape
      have hz := H.col_dense one_ne_zero one_ne_zero
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by linear_combination hz.1-hz.2))
    | q hx' hy' hu' hv' =>
      have hz := O.lastComp0 (by rw [hy,hv]; exact hR)
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
    | r hx' hy' hu' hv' =>
      have hz := O.lastComp0 (by rw [hy,hv]; exact hR)
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
    | s hx' hy' hy1' hu' hv' =>
      have hz := O.lastComp0 (by rw [hy,hv]; exact hR)
      exact False.elim ((one_ne_zero : (1:K) ≠ 0) (by simpa [hx,hx'] using hz))
  | s hx hy hy1 hu hv =>
    cases h' with
    | p hy' hu' hv' =>
      have H : TwoShape 1 1 1 (-(x'*v)) := by
        simpa [hx,hu,hy',hu',hv'] using O.lastShape
      exact False.elim (one_ne_zero (H.col_dense one_ne_zero one_ne_zero).1)
    | q hx' hy' hu' hv' =>
      have H : TwoShape 1 (-(lam⁻¹*y)) 1 1 := by
        simpa [hx,hu,hx',hy',hu',hv'] using O.lastShape
      exact False.elim (one_ne_zero
        (H.col_dense one_ne_zero (neg_ne_zero.mpr (mul_ne_zero hinv hy))).1)
    | r hx' hy' hu' hv' =>
      have H : TwoShape 1 (lam⁻¹-lam⁻¹*y) 1 0 := by
        simpa [hx,hu,hx',hy',hu',hv'] using O.lastShape
      have hn : lam⁻¹-lam⁻¹*y≠0 := by
        have he : lam⁻¹-lam⁻¹*y=lam⁻¹*(1-y) := by ring
        rw [he]
        exact mul_ne_zero hinv (sub_ne_zero.mpr hy1.symm)
      exact False.elim (one_ne_zero (H.col_dense one_ne_zero hn).1)
    | s hx' hy' hy1' hu' hv' =>
      have H : TwoShape 1 (-(y'-1)⁻¹) 1 y' := by
        simpa [hx,hu,hx',hu',hv'] using O.lastShape
      exact False.elim (one_ne_zero
        (H.col_dense one_ne_zero (neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hy1')))).1)

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.cross_table
