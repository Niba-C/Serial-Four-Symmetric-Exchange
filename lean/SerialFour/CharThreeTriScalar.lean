import SerialFour.CharThreeResidualDense

open Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K : Type*} [Field K]

/-- The four possible normalized active-end shapes of the triangular
trace-free residual frame. Coordinates are x,y,1 and u,v,1. -/
inductive TriType (lam x y u v : K) : Prop
  | p (hy : y=0) (hu : u=0) (hv : v=1)
  | q (hx : x=0) (hy : y=1) (hu : u=lam⁻¹) (hv : v=0)
  | r (hx : x=0) (hy : y=0) (hu : u=lam⁻¹) (hv : v=lam⁻¹)
  | s (hx : x=0) (hy : y≠0) (hy1 : y≠1) (hu : u=0) (hv : v= -(y-1)⁻¹)

theorem tri_type_of_scalar {lam x y u v : K}
    (hl : lam≠0) (hl1 : lam≠1)
    (htrace : 1+(x-lam-(y-1))*u+(y-1)*v=0)
    (hdiag : 1+(x-lam)*u=0 ∨ 1+(y-1)*v=0)
    (hX : x*u≠0 → y=0 ∧ v=0)
    (hY : y*v≠0 → x=0 ∧ u=0) : TriType lam x y u v := by
  by_cases hx : x*u=0
  · by_cases hy : y*v=0
    · rcases hdiag with hd|hd
      · have hu : u≠0 := by intro h; rw [h,mul_zero,add_zero] at hd; exact one_ne_zero hd
        have hx0 := (mul_eq_zero.mp hx).resolve_right hu
        have hu' : u=lam⁻¹ := by
          rw [hx0,zero_sub] at hd
          apply mul_left_cancel₀ hl
          rw [mul_inv_cancel₀ hl]
          linear_combination -hd
        have hh : (y-1)*(v-u)=0 := by linear_combination htrace-hd
        rcases mul_eq_zero.mp hh with hy1|hv
        · have hy' := sub_eq_zero.mp hy1
          have hv0 : v=0 := by rw [hy',one_mul] at hy; exact hy
          exact TriType.q hx0 hy' hu' hv0
        · have hv' := sub_eq_zero.mp hv
          have hy0 : y=0 := (mul_eq_zero.mp hy).resolve_right (by rw [hv']; exact hu)
          exact TriType.r hx0 hy0 hu' (hv'.trans hu')
      · have hv : v≠0 := by intro h; rw [h,mul_zero,add_zero] at hd; exact one_ne_zero hd
        have hy0 := (mul_eq_zero.mp hy).resolve_right hv
        have hv1 : v=1 := by
          rw [hy0,zero_sub,neg_mul,one_mul] at hd
          linear_combination -hd
        have htrace' := htrace
        rw [hy0] at htrace'
        have hd' := hd
        rw [hy0] at hd'
        have hh : (1-lam)*u=0 := by linear_combination htrace'-hx-hd'
        have hne : 1-lam≠0 := sub_ne_zero.mpr hl1.symm
        exact TriType.p hy0 ((mul_eq_zero.mp hh).resolve_left hne) hv1
    · obtain ⟨hx0,hu0⟩ := hY hy
      have hy0 : y≠0 := (mul_ne_zero_iff.mp hy).1
      have hy1 : y≠1 := by
        intro h
        rw [hx0,hu0,mul_zero,add_zero,h,sub_self,zero_mul,add_zero] at htrace
        exact one_ne_zero htrace
      have hv' : v= -(y-1)⁻¹ := by
        rw [hx0,hu0,mul_zero,add_zero] at htrace
        apply mul_left_cancel₀ (sub_ne_zero.mpr hy1)
        rw [mul_neg,mul_inv_cancel₀ (sub_ne_zero.mpr hy1)]
        linear_combination htrace
      exact TriType.s hx0 hy0 hy1 hu0 hv'
  · obtain ⟨hy,hv⟩ := hX hx
    have hd : 1+(x-lam)*u=0 := hdiag.resolve_right (by simp [hy,hv])
    rw [hy,hv] at htrace
    have hu : u=0 := by linear_combination htrace-hd
    exact False.elim ((mul_ne_zero_iff.mp hx).2 hu)

theorem tri_type_other_diag {lam x y u v : K} (hl : lam≠0) (hl1 : lam≠1)
    (h : TriType lam x y u v) :
    1+(x-lam)*u≠0 ∨ 1+(y-1)*v≠0 := by
  cases h with
  | p hy hu hv => exact Or.inl (by simp [hu])
  | q hx hy hu hv => exact Or.inr (by simp [hv])
  | r hx hy hu hv =>
    right
    rw [hy,hv,zero_sub,neg_mul,one_mul]
    intro hz
    apply hl1
    field_simp [hl] at hz
    linear_combination hz
  | s hx hy hy1 hu hv => exact Or.inl (by simp [hu])

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.tri_type_of_scalar
