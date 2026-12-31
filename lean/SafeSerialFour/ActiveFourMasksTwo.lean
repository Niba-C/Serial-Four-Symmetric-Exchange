import SafeSerialFour.ActiveFourMasks

open Matrix SafeSerialFour.ActiveFourCert SafeSerialFour.ActiveFourShape
open scoped BigOperators
namespace SafeSerialFour.ActiveFourMasks
noncomputable section
set_option maxHeartbeats 2000000
open Classical
variable {K : Type} [Field K]

/-- Actual two-trace weighted matrix. The b0 output is determined by
the already computed b1 and v2, exactly using ab=tu; treating these
as independent sums would be a different certificate. -/
theorem two_actual_rows (X Y V U:Mat4 K) (hx:X*V=1) (hy:U*Y=1)
    {t a b0 u0 c e d:K} (ht:t≠0) (ha:a≠0) (hb:b0≠0) (hu:u0≠0)
    (hc:c≠0) (he:e≠0) (hd:d≠0) (hRank:a*b0=t*u0)
    (hY:Y=twoMatrix t a b0 u0 c e d*V) (hX:X=U*twoMatrix t a b0 u0 c e d)
    (i:Fin 4) : actualRow X Y V U i∈rows 2 := by
  let M:=actualRow X Y V U i
  let x:=X i
  let v:=fun j=>V j i
  let b:=fun j=>Y j i
  let u:=U i
  have bx0:b 0=t*v 0+a*v 1+c*v 2:=by
    rw [show b 0=Y 0 i from rfl,hY]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx1:b 1=b0*v 0+u0*v 1:=by
    rw [show b 1=Y 1 i from rfl,hY]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx2:b 2=e*v 3:=by
    rw [show b 2=Y 2 i from rfl,hY]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx3:b 3=d*v 1:=by
    rw [show b 3=Y 3 i from rfl,hY]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have xu0:x 0=t*u 0+b0*u 1:=by
    rw [show x 0=X i 0 from rfl,hX]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu1:x 1=a*u 0+u0*u 1+d*u 3:=by
    rw [show x 1=X i 1 from rfl,hX]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu2:x 2=c*u 0:=by
    rw [show x 2=X i 2 from rfl,hX]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu3:x 3=e*u 2:=by
    rw [show x 3=X i 3 from rfl,hX]
    simp [twoMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have bu:b 0=(t/b0)*b 1+c*v 2 := by
    rw [bx0,bx1]
    field_simp [hb]
    linear_combination (v 1)*hRank
  have ueq0:u 0=x 2/c := by apply (eq_div_iff hc).mpr; simpa [mul_comm] using xu2.symm
  have ueq1:u 1=(1/b0)*x 0+(-t/(b0*c))*x 2 := by
    calc
      u 1=(x 0-t*u 0)/b0 := by apply (eq_div_iff hb).mpr; linear_combination -xu0
      _ = _ := by rw [ueq0]; field_simp [hb,hc]; ring
  have ueq3:u 3=(1/d)*x 1+(-u0/(b0*d))*x 0 := by
    have h : d*u 3=x 1-(u0/b0)*x 0 := by
      rw [xu1,xu0]
      field_simp [hb]
      linear_combination -(u 0)*hRank
    calc
      u 3=(x 1-(u0/b0)*x 0)/d := by apply (eq_div_iff hd).mpr; simpa [mul_comm] using h
      _ = _ := by field_simp [hb,hd]; ring
  have B1:nz (b 1)∈opt (nz (v 0)) (nz (v 1)) := by
    rw [bx1]
    exact sum_bit_option _ _ _ _ hb hu
  have B0:nz (b 0)∈opt (nz (b 1)) (nz (v 2)) := by
    rw [bu]
    exact sum_bit_option _ _ _ _ (div_ne_zero ht hb) hc
  have B2:nz (b 2)=nz (v 3):=by rw [bx2,scalar_bit _ _ he]
  have B3:nz (b 3)=nz (v 1):=by rw [bx3,scalar_bit _ _ hd]
  have U0:nz (u 0)=nz (x 2):=by rw [xu2,scalar_bit _ _ hc]
  have U2:nz (u 2)=nz (x 3):=by rw [xu3,scalar_bit _ _ he]
  have U1:nz (u 1)∈opt (nz (x 0)) (nz (x 2)) := by
    rw [ueq1]
    exact sum_bit_option _ _ _ _ (one_div_ne_zero hb) (div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero hb hc))
  have U3:nz (u 3)∈opt (nz (x 1)) (nz (x 0)) := by
    rw [ueq3]
    exact sum_bit_option _ _ _ _ (one_div_ne_zero hd) (div_ne_zero (neg_ne_zero.mpr hu) (mul_ne_zero hb hd))
  have H:=actual_inter X Y V U hx hy i
  have Hx : M.x < 16 := by change mask x < 16; exact mask_lt16 x
  have Hv : M.v < 16 := by change mask v < 16; exact mask_lt16 v
  have eq:M=make2 M.x M.v (nz (b 1)) (nz (b 0)) (nz (u 1)) (nz (u 3)) := by
    change Row.mk (mask x) (mask v) (mask b) (mask u)=make2 (mask x) (mask v) (nz (b 1)) (nz (b 0)) (nz (u 1)) (nz (u 3))
    simp only [make2,bit_mask0,bit_mask1,bit_mask2,bit_mask3]
    simp [mask,B2,B3,U0,U2]
  apply generated_in_rows 2 (by decide) M Hx Hv H.1 H.2
  simp only [show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨nz (b 1),by simpa [M,actualRow,v] using B1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨nz (b 0),by simpa [M,actualRow,v] using B0,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨nz (u 1),by simpa [M,actualRow,x] using U1,?_⟩
  apply List.mem_map.mpr
  exact ⟨nz (u 3),by simpa [M,actualRow,x] using U3,eq.symm⟩

end
end SafeSerialFour.ActiveFourMasks

#print axioms SafeSerialFour.ActiveFourMasks.two_actual_rows
