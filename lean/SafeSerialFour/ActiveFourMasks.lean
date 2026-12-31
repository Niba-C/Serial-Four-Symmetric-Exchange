import SafeSerialFour.ActiveFourCertBase
import SafeSerialFour.ActiveFourCanonical

open Matrix SafeSerialFour.ActiveFourCert SafeSerialFour.ActiveFourShape
open scoped BigOperators
namespace SafeSerialFour.ActiveFourMasks
noncomputable section
set_option maxHeartbeats 2000000
open Classical
variable {K : Type} [Field K]

/-- Exact support bits of arbitrary field entries. -/
def nz (x:K) : Bool := decide (x ≠ 0)
@[simp] theorem nz_true (x:K) : nz x=true↔x ≠ 0 := by simp [nz]
@[simp] theorem nz_false (x:K) : nz x=false↔x=0 := by simp [nz]
theorem nz_mul (x y:K) : nz (x*y)= (nz x && nz y) := by
  by_cases hx:x=0 <;> by_cases hy:y=0 <;> simp [nz,hx,hy,mul_ne_zero]

def mask (x:Fin 4 → K) : Nat := pack (nz (x 0)) (nz (x 1)) (nz (x 2)) (nz (x 3))

theorem bit_pack (a b c d:Bool) (j:Fin 4) :
    bit (pack a b c d) j.val= (![a,b,c,d] : Fin 4 → Bool) j := by
  cases a <;> cases b <;> cases c <;> cases d <;> fin_cases j <;> decide

theorem bit_mask (x:Fin 4 → K) (j:Fin 4) : bit (mask x) j.val=nz (x j) := by
  rw [mask,bit_pack]
  fin_cases j <;> rfl

@[simp] theorem bit_mask0 (x:Fin 4 → K) : bit (mask x) 0=nz (x 0) := bit_mask x 0
@[simp] theorem bit_mask1 (x:Fin 4 → K) : bit (mask x) 1=nz (x 1) := bit_mask x 1
@[simp] theorem bit_mask2 (x:Fin 4 → K) : bit (mask x) 2=nz (x 2) := bit_mask x 2
@[simp] theorem bit_mask3 (x:Fin 4 → K) : bit (mask x) 3=nz (x 3) := bit_mask x 3

theorem pack_lt16 (a b c d:Bool) : pack a b c d < 16 := by cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem mask_lt16 (x:Fin 4 → K) : mask x < 16 := pack_lt16 _ _ _ _

theorem scalar_bit (x c:K) (hc:c ≠ 0) : nz (c*x)=nz x := by rw [nz_mul,(nz_true c).mpr hc,Bool.true_and]
theorem scalar_bit_right (x c:K) (hc:c ≠ 0) : nz (x*c)=nz x := by rw [mul_comm,scalar_bit x c hc]

theorem sum_bit_option (a b x y:K) (ha:a ≠ 0) (hb:b ≠ 0) :
    nz (a*x+b*y)∈opt (nz x) (nz y) := by
  by_cases hx:x=0 <;> by_cases hy:y=0
  · simp [hx,hy,nz,opt]
  · simp [hx,hy,nz,opt,mul_ne_zero hb hy]
  · simp [hx,hy,nz,opt,mul_ne_zero ha hx]
  · have hX := (nz_true x).mpr hx
    have hY := (nz_true y).mpr hy
    rw [hX,hY]
    cases nz (a*x+b*y) <;> decide

theorem labels_filter_count (p:Nat→Bool) :
    (labels.filter p).length=(p 0).toNat+(p 1).toNat+(p 2).toNat+(p 3).toNat := by
  cases h0:p 0 <;> cases h1:p 1 <;> cases h2:p 2 <;> cases h3:p 3 <;>
    simp [labels,h0,h1,h2,h3]

theorem inter_formula (x v:Fin 4→K) :
    inter (mask x) (mask v)=(nz (x 0*v 0)).toNat+(nz (x 1*v 1)).toNat+
      (nz (x 2*v 2)).toNat+(nz (x 3*v 3)).toNat := by
  rw [inter,labels_filter_count]
  simp only [bit_mask0,bit_mask1,bit_mask2,bit_mask3,←nz_mul]

/-- A dot product equal to one has a nonempty support intersection. -/
theorem inter_pos_of_dot_one (x v:Fin 4 → K) (h:∑ j,x j*v j=1) :
    0 < inter (mask x) (mask v) := by
  rw [Fin.sum_univ_four] at h
  by_contra! hz
  have he : inter (mask x) (mask v)=0 := by omega
  rw [inter_formula] at he
  by_cases h0:x 0*v 0=0 <;> by_cases h1:x 1*v 1=0 <;>
    by_cases h2:x 2*v 2=0 <;> by_cases h3:x 3*v 3=0 <;>
      simp [nz,h0,h1,h2,h3] at he h

/-- Off-diagonal orthogonality forbids a singleton support intersection. -/
theorem inter_ne_one_of_dot_zero (x v:Fin 4 → K) (h:∑ j,x j*v j=0) :
    inter (mask x) (mask v) ≠ 1 := by
  rw [Fin.sum_univ_four] at h
  intro he
  rw [inter_formula] at he
  by_cases h0:x 0*v 0=0 <;> by_cases h1:x 1*v 1=0 <;>
    by_cases h2:x 2*v 2=0 <;> by_cases h3:x 3*v 3=0 <;>
      simp [nz,h0,h1,h2,h3] at he h <;> contradiction

/-- Four actual square factors. x,u are rows, v,b are columns. -/
def actualRow (X Y V U:Mat4 K) (i:Fin 4) : Row :=
  ⟨mask (X i),mask (fun j=> V j i),mask (fun j=> Y j i),mask (U i)⟩

theorem actual_fwd (X Y V U:Mat4 K) (i j:Fin 4) :
    fwd (actualRow X Y V U i) j.val=true↔X i j*Y j i ≠ 0 := by
  unfold fwd actualRow
  rw [bit_mask,bit_mask,←nz_mul,nz_true]
theorem actual_rev (X Y V U:Mat4 K) (i j:Fin 4) :
    rev (actualRow X Y V U i) j.val=true↔V j i*U i j ≠ 0 := by
  unfold rev actualRow
  rw [bit_mask,bit_mask,←nz_mul,nz_true]
theorem actual_x (X Y V U:Mat4 K) (i j:Fin 4) :
    bit (actualRow X Y V U i).x j.val=true↔X i j ≠ 0 := by
  unfold actualRow
  rw [bit_mask,nz_true]
theorem actual_b (X Y V U:Mat4 K) (i j:Fin 4) :
    bit (actualRow X Y V U i).b j.val=true↔Y j i ≠ 0 := by
  unfold actualRow
  rw [bit_mask,nz_true]

theorem actual_inter (X Y V U:Mat4 K) (hx:X*V=1) (hy:U*Y=1) (i:Fin 4) :
    0 < inter (actualRow X Y V U i).x (actualRow X Y V U i).v ∧
    0 < inter (actualRow X Y V U i).b (actualRow X Y V U i).u := by
  have Hx : ∑ j,X i j*V j i=1 := by
    have ht:=congrArg (fun M:Mat4 K=> M i i) hx
    simpa [Matrix.mul_apply] using ht
  have Hy : ∑ j,Y j i*U i j=1 := by
    have ht:=congrArg (fun M:Mat4 K=> M i i) hy
    simpa [Matrix.mul_apply,mul_comm] using ht
  change 0 < inter (mask (X i)) (mask (fun j=>V j i)) ∧
    0 < inter (mask (fun j=>Y j i)) (mask (U i))
  exact ⟨inter_pos_of_dot_one (X i) (fun j=>V j i) Hx,
    inter_pos_of_dot_one (fun j=>Y j i) (U i) Hy⟩

theorem actual_compatible (X Y V U:Mat4 K) (hx:X*V=1) (hy:U*Y=1)
    (i j:Fin 4) (hne:i ≠ j) :
    compatible (actualRow X Y V U i) (actualRow X Y V U j)=true := by
  have Hx (r s:Fin 4) (hne:r ≠ s) : ∑ k,X r k*V k s=0 := by
    have ht:=congrArg (fun M:Mat4 K=> M r s) hx
    simpa [Matrix.mul_apply,Matrix.one_apply,hne] using ht
  have Hy (r s:Fin 4) (hne:r ≠ s) : ∑ k,Y k r*U s k=0 := by
    have ht:=congrArg (fun M:Mat4 K=> M s r) hy
    simpa [Matrix.mul_apply,Matrix.one_apply,hne.symm,mul_comm] using ht
  have a:=inter_ne_one_of_dot_zero (X i) (fun k=> V k j) (Hx i j hne)
  have b:=inter_ne_one_of_dot_zero (X j) (fun k=> V k i) (Hx j i hne.symm)
  have c:=inter_ne_one_of_dot_zero (fun k=> Y k i) (U j) (Hy i j hne)
  have d:=inter_ne_one_of_dot_zero (fun k=> Y k j) (U i) (Hy j i hne.symm)
  simp [compatible,actualRow,a,b,c,d]

/-- Use an explicitly generated row to attach the actual nonempty
diagonal intersections, rather than assuming an allowed support. -/
theorem generated_in_rows (n : Nat) (hn:n ≤ 2) (r:Row)
    (hx:r.x < 16) (hv:r.v < 16) (hxv:inter r.x r.v> 0) (hbu:inter r.b r.u> 0)
    (hgen : r∈(if n=0 then [make0 r.x r.v]
      else if n=1 then (opt (bit r.v 0) (bit r.v 1)).flatMap fun b0=>
        (opt (bit r.x 0) (bit r.x 1)).map fun u3=> make1 r.x r.v b0 u3
      else (opt (bit r.v 0) (bit r.v 1)).flatMap fun b1=>
        (opt b1 (bit r.v 2)).flatMap fun b0=>
          (opt (bit r.x 0) (bit r.x 2)).flatMap fun u1=>
            (opt (bit r.x 1) (bit r.x 0)).map fun u3=> make2 r.x r.v b1 b0 u1 u3)) :
    r∈rows n := by
  rw [rows_generated n hn]
  unfold generatedRows
  apply List.mem_flatMap.mpr
  refine ⟨r.x,List.mem_range.mpr hx,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.v,List.mem_range.mpr hv,?_⟩
  simp only [if_neg (ne_of_gt hxv),List.mem_filter,decide_eq_true_eq]
  exact ⟨hgen,hbu⟩

/-- Weighted one-trace cycle: the actual products imply precisely the
relaxed support transitions used in the certificate. When t=0 the
two possible cancellations reduce to individual nonzero scalings. -/
theorem cycle_actual_rows (X Y V U:Mat4 K) (hx:X*V=1) (hy:U*Y=1)
    {t p q r s:K} (hp:p ≠ 0) (hq:q ≠ 0) (hr:r ≠ 0) (hs:s ≠ 0)
    (hY:Y=cycleMatrix t p q r s*V) (hX:X=U*cycleMatrix t p q r s)
    (i:Fin 4) : actualRow X Y V U i∈rows (if t=0 then 0 else 1) := by
  let M:=actualRow X Y V U i
  let x:=X i
  let v:=fun j=> V j i
  let b:=fun j=> Y j i
  let u:=U i
  have bx0:b 0=t*v 0+p*v 1:=by rw [show b 0=Y 0 i from rfl,hY]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx1:b 1=q*v 2:=by rw [show b 1=Y 1 i from rfl,hY]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx2:b 2=r*v 3:=by rw [show b 2=Y 2 i from rfl,hY]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have bx3:b 3=s*v 0:=by rw [show b 3=Y 3 i from rfl,hY]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,v]
  have xu0:x 0=t*u 0+s*u 3:=by rw [show x 0=X i 0 from rfl,hX]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu1:x 1=p*u 0:=by rw [show x 1=X i 1 from rfl,hX]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu2:x 2=q*u 1:=by rw [show x 2=X i 2 from rfl,hX]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have xu3:x 3=r*u 2:=by rw [show x 3=X i 3 from rfl,hX]; simp [cycleMatrix,Matrix.mul_apply,Fin.sum_univ_four,u,mul_comm]
  have u0:u 0=x 1/p := by apply (eq_div_iff hp).mpr; simpa [mul_comm] using xu1.symm
  have u1:nz (u 1)=nz (x 2):=by rw [xu2,scalar_bit _ _ hq]
  have u2:nz (u 2)=nz (x 3):=by rw [xu3,scalar_bit _ _ hr]
  have u0':nz (u 0)=nz (x 1):=by rw [xu1,scalar_bit _ _ hp]
  have u3:u 3=(1/s)*x 0+(-t/(p*s))*x 1 := by
    calc
      u 3 = (x 0-t*u 0)/s := by apply (eq_div_iff hs).mpr; linear_combination -xu0
      _ = _ := by rw [u0]; field_simp [hp,hs]; ring
  have b1:nz (b 1)=nz (v 2):=by rw [bx1,scalar_bit _ _ hq]
  have b2:nz (b 2)=nz (v 3):=by rw [bx2,scalar_bit _ _ hr]
  have b3:nz (b 3)=nz (v 0):=by rw [bx3,scalar_bit _ _ hs]
  have H:=actual_inter X Y V U hx hy i
  have Hx : M.x < 16 := by change mask x < 16; exact mask_lt16 x
  have Hv : M.v < 16 := by change mask v < 16; exact mask_lt16 v
  by_cases ht:t=0
  · have b0:nz (b 0)=nz (v 1) := by rw [bx0,ht,zero_mul,zero_add,scalar_bit _ _ hp]
    have u3':nz (u 3)=nz (x 0) := by
      rw [u3,ht,neg_zero,zero_div,zero_mul,add_zero,scalar_bit _ _ (one_div_ne_zero hs)]
    have eq : M=make0 M.x M.v := by
      change Row.mk (mask x) (mask v) (mask b) (mask u)=make0 (mask x) (mask v)
      simp only [make0,bit_mask0,bit_mask1,bit_mask2,bit_mask3]
      simp [mask,b0,b1,b2,b3,u0',u1,u2,u3']
    rw [if_pos ht]
    apply generated_in_rows 0 (by decide) M Hx Hv H.1 H.2
    change M∈[make0 M.x M.v]
    exact List.mem_singleton.mpr eq
  · have b0:nz (b 0)∈opt (nz (v 0)) (nz (v 1)) := by
      rw [bx0]; exact sum_bit_option _ _ _ _ ht hp
    have u3':nz (u 3)∈opt (nz (x 0)) (nz (x 1)) := by
      rw [u3]; exact sum_bit_option _ _ _ _ (one_div_ne_zero hs)
        (div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero hp hs))
    have eq : M=make1 M.x M.v (nz (b 0)) (nz (u 3)) := by
      change Row.mk (mask x) (mask v) (mask b) (mask u)=make1 (mask x) (mask v) (nz (b 0)) (nz (u 3))
      simp only [make1,bit_mask0,bit_mask1,bit_mask2,bit_mask3]
      simp [mask,b1,b2,b3,u0',u1,u2]
    rw [if_neg ht]
    apply generated_in_rows 1 (by decide) M Hx Hv H.1 H.2
    simp only [Nat.one_ne_zero,if_false,if_true]
    apply List.mem_flatMap.mpr
    refine ⟨nz (b 0),by simpa [M,actualRow,v] using b0,?_⟩
    apply List.mem_map.mpr
    exact ⟨nz (u 3),by simpa [M,actualRow,x] using u3',eq.symm⟩

end
end SafeSerialFour.ActiveFourMasks

#print axioms SafeSerialFour.ActiveFourMasks.actual_compatible
#print axioms SafeSerialFour.ActiveFourMasks.cycle_actual_rows
