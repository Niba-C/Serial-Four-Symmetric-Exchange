import SafeSerialFour.SafeCharFour
import SafeSerialFour.OmittedTwoActive

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

structure OmittedPivotShape (A B : Matrix (Fin 3) (Fin 3) K)
    (c i j g p q : Fin 3) : Prop where
  A_ip : minorA3 A c i g p≠0
  A_jq : minorA3 A c j g q≠0
  A_jp : minorA3 A c j g p=0
  A_iq : minorA3 A c i g q=0
  B_ip : minorB3 B c i g p=0
  B_jq : minorB3 B c j g q=0
  B_jp : minorB3 B c j g p≠0
  B_iq : minorB3 B c i g q≠0
  A_jp_zero : A j p=0
  A_iq_zero : A i q=0
  B_pi_zero : B p i=0
  B_qj_zero : B q j=0

theorem omitted_indepA_zeroB {A B : Matrix (Fin 3) (Fin 3) K}
    {c i g p : Fin 3} (cg : A c g*B g c≠0)
    (pc : A c p*B p c=0) (pi : A i p*B p i=0)
    (ma : minorA3 A c i g p≠0) (mb : minorB3 B c i g p=0) :
    B p i=0 := by
  by_contra bi
  have bc : B p c≠0 := by
    intro z
    exact mul_ne_zero (mul_ne_zero_iff.mp cg).2 bi (by simpa [minorB3,z] using mb)
  have ac := (mul_eq_zero.mp pc).resolve_right bc
  have ai := (mul_eq_zero.mp pi).resolve_right bi
  exact ma (by simp [minorA3,ac,ai])

theorem omitted_indepB_zeroA {A B : Matrix (Fin 3) (Fin 3) K}
    {c i g p : Fin 3} (cg : A c g*B g c≠0)
    (pc : A c p*B p c=0) (pi : A i p*B p i=0)
    (ma : minorA3 A c i g p=0) (mb : minorB3 B c i g p≠0) :
    A i p=0 := by
  exact omitted_indepA_zeroB (A:=B.transpose) (B:=A.transpose)
    (by simpa [mul_comm] using cg) (by simpa [mul_comm] using pc)
    (by simpa [mul_comm] using pi) (by simpa [minorA3,minorB3,mul_comm] using mb)
    (by simpa [minorA3,minorB3,mul_comm] using ma)

theorem omitted_pivot_shape_orient [SafeCharFour K]
    {A B : Matrix (Fin 3) (Fin 3) K} (hB : B.det≠0) (no : NoLocalReach A B)
    {c i j g p q : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (hgp : g≠p) (hgq : g≠q) (hpq : p≠q)
    (cg : A c g*B g c≠0) (inP : ∀ t,A t p*B p t=0) (inQ : ∀ t,A t q*B q t=0)
    (api : minorA3 A c i g p≠0) (aqj : minorA3 A c j g q≠0) :
    OmittedPivotShape A B c i j g p q := by
  have bpi := (mul_eq_zero.mp (noLocal_product no (i:=c) (j:=i) (g:=g) (h:=p) (Or.inl cg))).resolve_left api
  have bqj := (mul_eq_zero.mp (noLocal_product no (i:=c) (j:=j) (g:=g) (h:=q) (Or.inl cg))).resolve_left aqj
  have bother : minorB3 B c i g q * minorB3 B c j g p≠0 := by
    intro z
    have eq := det_minorB3 B c i j g p q
    rw [bpi,bqj,zero_mul,zero_sub,z,neg_zero] at eq
    exact mul_ne_zero (mul_ne_zero_iff.mp cg).2
      (det_reorder3_ne B hB hgp hgq hpq hci hcj hij) eq.symm
  obtain ⟨bqi,bpj⟩ := mul_ne_zero_iff.mp bother
  have apj := (mul_eq_zero.mp (noLocal_product no (i:=c) (j:=j) (g:=g) (h:=p) (Or.inl cg))).resolve_right bpj
  have aqi := (mul_eq_zero.mp (noLocal_product no (i:=c) (j:=i) (g:=g) (h:=q) (Or.inl cg))).resolve_right bqi
  exact ⟨api,aqj,apj,aqi,bpi,bqj,bpj,bqi,
    omitted_indepB_zeroA cg (inP c) (inP j) apj bpj,
    omitted_indepB_zeroA cg (inQ c) (inQ i) aqi bqi,
    omitted_indepA_zeroB cg (inP c) (inP i) api bpi,
    omitted_indepA_zeroB cg (inQ c) (inQ j) aqj bqj⟩

theorem omitted_pivot_shape [SafeCharFour K]
    (A B : Matrix (Fin 3) (Fin 3) K) (hA : A.det≠0) (hB : B.det≠0)
    (no : NoLocalReach A B)
    {c i j g p q : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (hgp : g≠p) (hgq : g≠q) (hpq : p≠q)
    (cg : A c g*B g c≠0) (inP : ∀ t,A t p*B p t=0) (inQ : ∀ t,A t q*B q t=0) :
    OmittedPivotShape A B c i j g p q ∨ OmittedPivotShape A B c j i g p q := by
  by_cases ne : minorA3 A c i g p*minorA3 A c j g q≠0
  · exact Or.inl (omitted_pivot_shape_orient hB no hci hcj hij hgp hgq hpq cg inP inQ
      (mul_ne_zero_iff.mp ne).1 (mul_ne_zero_iff.mp ne).2)
  · have other : minorA3 A c j g p*minorA3 A c i g q≠0 := by
      intro z
      have eq := det_minorA3 A c i j g p q
      rw [not_not.mp ne,mul_comm (minorA3 A c i g q),z,sub_self] at eq
      exact mul_ne_zero (mul_ne_zero_iff.mp cg).1
        (det_reorder3_ne A hA hci hcj hij hgp hgq hpq) eq.symm
    exact Or.inr (omitted_pivot_shape_orient hB no hcj hci hij.symm hgp hgq hpq cg inP inQ
      (mul_ne_zero_iff.mp other).1 (mul_ne_zero_iff.mp other).2)

/-- If both omitted columns are nonzero at the pivot row, the retaining
column is locally pure and the two other columns have the specified
nonzero residual entries. -/
theorem OmittedPivotShape.pure_retainingA
    {A B : Matrix (Fin 3) (Fin 3) K} {c i j g p q : Fin 3}
    (S : OmittedPivotShape A B c i j g p q)
    (ap : A c p≠0) (aq : A c q≠0) :
    A i g=0 ∧ A j g=0 ∧ A i p≠0 ∧ A j q≠0 := by
  have aig : A i g=0 := by
    have e := S.A_iq
    unfold minorA3 at e
    rw [S.A_iq_zero,mul_zero,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left aq
  have ajg : A j g=0 := by
    have e := S.A_jp
    unfold minorA3 at e
    rw [S.A_jp_zero,mul_zero,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left ap
  exact ⟨aig,ajg,fun e=>S.A_ip (by simp [minorA3,aig,e]),
    fun e=>S.A_jq (by simp [minorA3,ajg,e])⟩

end
end SafeSerialFour
#print axioms SafeSerialFour.omitted_pivot_shape
#print axioms SafeSerialFour.OmittedPivotShape.pure_retainingA
