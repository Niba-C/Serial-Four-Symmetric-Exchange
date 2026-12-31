import SerialFour.CharThreeTriTable

open Matrix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

theorem impossible_zero_yv {lam x y u v : K} (hl : lam≠0)
    (h : TriType lam x y u v) (hy : y=0) (hv : v=0) : False := by
  cases h with
  | p _ _ hh => exact one_ne_zero (hh.symm.trans hv)
  | q _ hh _ _ => exact one_ne_zero (hh.symm.trans hy)
  | r _ _ _ hh => exact (inv_ne_zero hl) (hh.symm.trans hv)
  | s _ hh _ _ _ => exact hh hy

namespace TriFrame
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} {lam : K}
variable (T : TriFrame A B lam)
include T

/-- Corrected Q/P* terminal: the second witness compensates the
MIDDLE row. Purity of an active projected donor and its trace
force the needed equation at the last row. -/
theorem impossible_qp {g e : J} (hg : lastActive A B g) (he : firstActive A B e)
    (hx : lx A g=0) (hy : ly A g=1) (hu : lu B g=lam⁻¹) (hv : lv B g=0)
    (hx' : fx B e=lam) (hy' : fy B e=0) (hu' : fu A e=0) (hv' : fv A e=1) : False := by
  have hdiag : (pivotA A 2 g*pivotB B 2 g) 1 1≠0 := by
    rw [T.diag_last1,hy,hv]
    simp
  have hComp (d : J) : A 0 d*(B d 0-B d 2*lam⁻¹)=0 := by
    have hh := residual_inactive_at_comp (no_pivot_serial2 T.noSerial hg.1 hg.2)
      (T.last_pair hg) (by decide : (0:Fin 2)≠1) hdiag d
    change (A 0 d-lx A g*A 2 d)*(B d 0-B d 2*lu B g)=0 at hh
    simpa [hx,hu] using hh
  have hGoal (d : J) : A 2 d*(B d 0-B d 2*lam⁻¹)=0 := by
    by_contra hn
    obtain ⟨hA2,hR⟩ := mul_ne_zero_iff.mp hn
    have hA0 := (mul_eq_zero.mp (hComp d)).resolve_right hR
    have hW : B d 2-B d 0*lam≠0 := by
      intro hz
      apply hR
      rw [sub_eq_zero.mp hz,mul_assoc,mul_inv_cancel₀ T.lambda_ne,mul_one,sub_self]
    have hpA : pivotA A 0 e 1 d≠0 := by
      change A 2 d-fu A e*A 0 d≠0
      simpa [hu',hA0] using hA2
    have hpB : pivotB B 0 e d 1≠0 := by
      change B d 2-B d 0*fx B e≠0
      simpa [hx'] using hW
    have hp := pure2_of_noSerial2 (no_pivot_serial2 T.noSerial he.1 he.2) (T.first_pair he)
      (show IsBilateral (pivotA A 0 e) (pivotB B 0 e) d from ⟨⟨1,hpA⟩,⟨1,hpB⟩⟩)
    have hA1 := hp.1.resolve_right hpA
    have hB1 := hp.2.resolve_right hpB
    change A 1 d-fv A e*A 0 d=0 at hA1
    change B d 1-B d 0*fy B e=0 at hB1
    rw [hA0,mul_zero,sub_zero] at hA1
    rw [hy',mul_zero,sub_zero] at hB1
    have hh := T.trace d
    rw [hA0,hA1,hB1] at hh
    have hEq : (B d 2-(lam-1)*B d 0)*A 2 d=0 := by linear_combination hh
    have hB2eq : B d 2=(lam-1)*B d 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hA2)
    have hB0 : B d 0≠0 := by
      intro hz
      exact hR (by simp [hB2eq,hz])
    have hB2 : B d 2≠0 := by
      rw [hB2eq]
      exact mul_ne_zero (sub_ne_zero.mpr T.lambda_ne_one) hB0
    have ht := T.last_type (show lastActive A B d from ⟨hA2,hB2⟩)
    exact impossible_zero_yv T.lambda_ne ht (by simp [ly,hA1]) (by simp [lv,hB1])
  have hEntry (d : J) : A 2 d*B d 2=lam*(A 2 d*B d 0) := by
    rcases mul_eq_zero.mp (hGoal d) with hz|hz
    · simp [hz]
    · have h : B d 0=B d 2*lam⁻¹ := sub_eq_zero.mp hz
      have hh : B d 2=lam*B d 0 := by
        rw [h]
        field_simp [T.lambda_ne]
      rw [hh]
      ring
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 2 2) T.prod
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 2 0) T.prod
  change (∑ d : J,A 2 d*B d 2)=1 at h0
  change (∑ d : J,A 2 d*B d 0)=0 at h1
  simp_rw [hEntry] at h0
  rw [←Finset.mul_sum,h1,mul_zero] at h0
  exact one_ne_zero h0.symm

/-- Mirrored P/Q* terminal, with no hidden symmetry assumption on
actual endpoints. -/
theorem impossible_pq {g e : J} (hg : lastActive A B g) (he : firstActive A B e)
    (hx : lx A g=lam) (hy : ly A g=0) (hu : lu B g=0) (hv : lv B g=1)
    (hx' : fx B e=0) (hy' : fy B e=1) (hu' : fu A e=lam⁻¹) (hv' : fv A e=0) : False := by
  have hdiag : (pivotA A 0 e*pivotB B 0 e) 0 0≠0 := by
    rw [T.diag_first0,hy',hv']
    simp
  have hComp (d : J) : (A 2 d-lam⁻¹*A 0 d)*B d 2=0 := by
    have hh := residual_inactive_at_comp (no_pivot_serial2 T.noSerial he.1 he.2)
      (T.first_pair he) (by decide : (1:Fin 2)≠0) hdiag d
    change (A 2 d-fu A e*A 0 d)*(B d 2-B d 0*fx B e)=0 at hh
    simpa [hx',hu'] using hh
  have hGoal (d : J) : (A 0 d-lam*A 2 d)*B d 0=0 := by
    by_contra hn
    obtain ⟨hC,hB0⟩ := mul_ne_zero_iff.mp hn
    have hR : A 2 d-lam⁻¹*A 0 d≠0 := by
      intro hz
      apply hC
      rw [sub_eq_zero.mp hz,←mul_assoc,mul_inv_cancel₀ T.lambda_ne,one_mul,sub_self]
    have hB2 := (mul_eq_zero.mp (hComp d)).resolve_left hR
    have hpA : pivotA A 2 g 0 d≠0 := by
      change A 0 d-lx A g*A 2 d≠0
      simpa [hx] using hC
    have hpB : pivotB B 2 g d 0≠0 := by
      change B d 0-B d 2*lu B g≠0
      simpa [hB2] using hB0
    have hp := pure2_of_noSerial2 (no_pivot_serial2 T.noSerial hg.1 hg.2) (T.last_pair hg)
      (show IsBilateral (pivotA A 2 g) (pivotB B 2 g) d from ⟨⟨0,hpA⟩,⟨0,hpB⟩⟩)
    have hA1 := hp.1.resolve_left hpA
    have hB1 := hp.2.resolve_left hpB
    change A 1 d-ly A g*A 2 d=0 at hA1
    change B d 1-B d 2*lv B g=0 at hB1
    rw [hy,zero_mul,sub_zero] at hA1
    rw [hB2,zero_mul,sub_zero] at hB1
    have hh := T.trace d
    rw [hA1,hB1,hB2] at hh
    have hEq : B d 0*(A 0 d-(lam-1)*A 2 d)=0 := by linear_combination hh
    have hA0eq := sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hB0)
    have hA2 : A 2 d≠0 := by
      intro hz
      apply hC
      rw [hA0eq,hz,mul_zero,mul_zero,sub_self]
    have hA0 : A 0 d≠0 := by rw [hA0eq]; exact mul_ne_zero (sub_ne_zero.mpr T.lambda_ne_one) hA2
    have ht := T.first_type (show firstActive A B d from ⟨hA0,hB0⟩)
    exact impossible_zero_yv T.lambda_ne ht (by simp [fy,hB1]) (by simp [fv,hA1])
  have hEntry (d : J) : A 0 d*B d 0=lam*(A 2 d*B d 0) := by
    rcases mul_eq_zero.mp (hGoal d) with hz|hz
    · rw [sub_eq_zero.mp hz]
      ring
    · simp [hz]
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 0 0) T.prod
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 2 0) T.prod
  change (∑ d : J,A 0 d*B d 0)=1 at h0
  change (∑ d : J,A 2 d*B d 0)=0 at h1
  simp_rw [hEntry] at h0
  rw [←Finset.mul_sum,h1,mul_zero] at h0
  exact one_ne_zero h0.symm

theorem impossible : False := by
  obtain ⟨g,hg⟩ := T.exists_last
  obtain ⟨e,he⟩ := T.exists_first
  have h := cross_table T.lambda_ne T.lambda_ne_one (T.last_type hg) (T.first_type he)
    (T.cross_oracle hg he)
  cases h with
  | pq hx hy hu hv hx' hy' hu' hv' => exact T.impossible_pq hg he hx hy hu hv hx' hy' hu' hv'
  | qp hx hy hu hv hx' hy' hu' hv' => exact T.impossible_qp hg he hx hy hu hv hx' hy' hu' hv'

end TriFrame

/-- Actual triangular trace-free residual theorem. -/
theorem serial3_tracefree_triangular (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (lam : K) (hl : lam≠0) (hl1 : lam≠1) (hProd : A*B=triMat lam)
    (hTrace : ∀ d, B d 0*(A 0 d-A 1 d+(1-lam)*A 2 d)+
      B d 1*(A 1 d-A 2 d)+B d 2*A 2 d=0)
    (hV : Viable3 A B) : Serial3 A B := by
  by_contra hNo
  exact (show TriFrame A B lam from ⟨hl,hl1,hProd,hTrace,hV,hNo⟩).impossible

end
end SerialFour.CharThree
#print axioms SerialFour.CharThree.serial3_tracefree_triangular
