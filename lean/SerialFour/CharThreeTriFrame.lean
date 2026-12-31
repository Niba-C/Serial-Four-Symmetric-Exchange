import SerialFour.CharThreeTriScalar

open Matrix
open scoped Matrix BigOperators
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def triMat (lam : K) : Matrix (Fin 3) (Fin 3) K := !![1,1,lam;0,1,1;0,0,1]

def lastActive (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (d : J) :=
  A 2 d≠0 ∧ B d 2≠0
def firstActive (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (d : J) :=
  A 0 d≠0 ∧ B d 0≠0

def lx (A : Matrix (Fin 3) J K) (d : J) := A 0 d/A 2 d
def ly (A : Matrix (Fin 3) J K) (d : J) := A 1 d/A 2 d
def lu (B : Matrix J (Fin 3) K) (d : J) := B d 0/B d 2
def lv (B : Matrix J (Fin 3) K) (d : J) := B d 1/B d 2

-- Reversed-transposed normalized variables at the first row.
def fx (B : Matrix J (Fin 3) K) (d : J) := B d 2/B d 0
def fy (B : Matrix J (Fin 3) K) (d : J) := B d 1/B d 0
def fu (A : Matrix (Fin 3) J K) (d : J) := A 2 d/A 0 d
def fv (A : Matrix (Fin 3) J K) (d : J) := A 1 d/A 0 d

structure TriFrame (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (lam : K) : Prop where
  lambda_ne : lam≠0
  lambda_ne_one : lam≠1
  prod : A*B=triMat lam
  trace : ∀ d, B d 0*(A 0 d-A 1 d+(1-lam)*A 2 d)+
    B d 1*(A 1 d-A 2 d)+B d 2*A 2 d=0
  viable : Viable3 A B
  noSerial : ¬Serial3 A B

namespace TriFrame
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} {lam : K}
variable (T : TriFrame A B lam)
include T

theorem last_entries {d : J} (hd : lastActive A B d) :
    A 0 d=lx A d*A 2 d ∧ A 1 d=ly A d*A 2 d ∧
    B d 0=lu B d*B d 2 ∧ B d 1=lv B d*B d 2 := by
  constructor
  · unfold lx; field_simp [hd.1]
  · constructor
    · unfold ly; field_simp [hd.1]
    · constructor
      · unfold lu; field_simp [hd.2]
      · unfold lv; field_simp [hd.2]

theorem first_entries {d : J} (hd : firstActive A B d) :
    B d 2=fx B d*B d 0 ∧ B d 1=fy B d*B d 0 ∧
    A 2 d=fu A d*A 0 d ∧ A 1 d=fv A d*A 0 d := by
  constructor
  · unfold fx; field_simp [hd.2]
  · constructor
    · unfold fy; field_simp [hd.2]
    · constructor
      · unfold fu; field_simp [hd.1]
      · unfold fv; field_simp [hd.1]

theorem last_trace {d : J} (hd : lastActive A B d) :
    1+(lx A d-lam-(ly A d-1))*lu B d+(ly A d-1)*lv B d=0 := by
  have ht := T.trace d
  unfold lx ly lu lv
  field_simp [hd.1,hd.2] <;> linear_combination ht

theorem first_trace {d : J} (hd : firstActive A B d) :
    1+(fx B d-lam-(fy B d-1))*fu A d+(fy B d-1)*fv A d=0 := by
  have ht := T.trace d
  unfold fx fy fu fv
  field_simp [hd.1,hd.2] <;> linear_combination ht

theorem diag_last0 (d : J) :
    (pivotA A 2 d*pivotB B 2 d) 0 0=1+(lx A d-lam)*lu B d := by
  rw [arbitrary_pivot_product,T.prod]
  change triMat lam 0 0-lx A d*triMat lam 2 0-triMat lam 0 2*lu B d+
    lx A d*triMat lam 2 2*lu B d=_
  simp [triMat] <;> ring

theorem diag_last1 (d : J) :
    (pivotA A 2 d*pivotB B 2 d) 1 1=1+(ly A d-1)*lv B d := by
  rw [arbitrary_pivot_product,T.prod]
  change triMat lam 1 1-ly A d*triMat lam 2 1-triMat lam 1 2*lv B d+
    ly A d*triMat lam 2 2*lv B d=_
  simp [triMat] <;> ring

theorem diag_first0 (d : J) :
    (pivotA A 0 d*pivotB B 0 d) 0 0=1+(fy B d-1)*fv A d := by
  rw [arbitrary_pivot_product,T.prod]
  change triMat lam 1 1-fv A d*triMat lam 0 1-triMat lam 1 0*fy B d+
    fv A d*triMat lam 0 0*fy B d=_
  simp [triMat] <;> ring

theorem diag_first1 (d : J) :
    (pivotA A 0 d*pivotB B 0 d) 1 1=1+(fx B d-lam)*fu A d := by
  rw [arbitrary_pivot_product,T.prod]
  change triMat lam 2 2-fu A d*triMat lam 0 2-triMat lam 2 0*fx B d+
    fu A d*triMat lam 0 0*fx B d=_
  simp [triMat] <;> ring

theorem last_pair {d : J} (hd : lastActive A B d) :
    ∃ h l, Compatible2 (pivotA A 2 d) (pivotB B 2 d) h l := by
  obtain ⟨h,l,hC⟩ := T.viable d ⟨⟨2,hd.1⟩,⟨2,hd.2⟩⟩
  exact ⟨h,l,compatible_pivot A B hd.1 hd.2 hC⟩

theorem first_pair {d : J} (hd : firstActive A B d) :
    ∃ h l, Compatible2 (pivotA A 0 d) (pivotB B 0 d) h l := by
  obtain ⟨h,l,hC⟩ := T.viable d ⟨⟨0,hd.1⟩,⟨0,hd.2⟩⟩
  exact ⟨h,l,compatible_pivot A B hd.1 hd.2 hC⟩

theorem last_type {d : J} (hd : lastActive A B d) :
    TriType lam (lx A d) (ly A d) (lu B d) (lv B d) := by
  have hdiag := residual_zero_diag (no_pivot_serial2 T.noSerial hd.1 hd.2) (T.last_pair hd)
  rw [T.diag_last0,T.diag_last1] at hdiag
  obtain ⟨ha0,ha1,hb0,hb1⟩ := T.last_entries hd
  apply tri_type_of_scalar T.lambda_ne T.lambda_ne_one (T.last_trace hd) hdiag
  · intro hne
    obtain ⟨hx,hu⟩ := mul_ne_zero_iff.mp hne
    have hA : A 0 d≠0 := by rw [ha0]; exact mul_ne_zero hx hd.1
    have hB : B d 0≠0 := by rw [hb0]; exact mul_ne_zero hu hd.2
    have h1 : A 1 d=0 ∧ B d 1=0 := by
      by_contra hn
      have hn' : A 1 d≠0 ∨ B d 1≠0 := by
        by_cases ha : A 1 d=0
        · exact Or.inr (fun hb=>hn ⟨ha,hb⟩)
        · exact Or.inl ha
      exact two_active_third_impossible A B T.noSerial T.viable
        (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
        hd.1 hd.2 hA hB hn'
    simp [ly,lv,h1.1,h1.2]
  · intro hne
    obtain ⟨hy,hv⟩ := mul_ne_zero_iff.mp hne
    have hA : A 1 d≠0 := by rw [ha1]; exact mul_ne_zero hy hd.1
    have hB : B d 1≠0 := by rw [hb1]; exact mul_ne_zero hv hd.2
    have h0 : A 0 d=0 ∧ B d 0=0 := by
      by_contra hn
      have hn' : A 0 d≠0 ∨ B d 0≠0 := by
        by_cases ha : A 0 d=0
        · exact Or.inr (fun hb=>hn ⟨ha,hb⟩)
        · exact Or.inl ha
      exact two_active_third_impossible A B T.noSerial T.viable
        (i:=2) (j:=1) (k:=0) (by decide) (by decide) (by decide)
        hd.1 hd.2 hA hB hn'
    simp [lx,lu,h0.1,h0.2]

theorem first_type {d : J} (hd : firstActive A B d) :
    TriType lam (fx B d) (fy B d) (fu A d) (fv A d) := by
  have hdiag := residual_zero_diag (no_pivot_serial2 T.noSerial hd.1 hd.2) (T.first_pair hd)
  rw [T.diag_first0,T.diag_first1,or_comm] at hdiag
  obtain ⟨hb2,hb1,ha2,ha1⟩ := T.first_entries hd
  apply tri_type_of_scalar T.lambda_ne T.lambda_ne_one (T.first_trace hd) hdiag
  · intro hne
    obtain ⟨hx,hu⟩ := mul_ne_zero_iff.mp hne
    have hA : A 2 d≠0 := by rw [ha2]; exact mul_ne_zero hu hd.1
    have hB : B d 2≠0 := by rw [hb2]; exact mul_ne_zero hx hd.2
    have h1 : A 1 d=0 ∧ B d 1=0 := by
      by_contra hn
      have hn' : A 1 d≠0 ∨ B d 1≠0 := by
        by_cases ha : A 1 d=0
        · exact Or.inr (fun hb=>hn ⟨ha,hb⟩)
        · exact Or.inl ha
      exact two_active_third_impossible A B T.noSerial T.viable
        (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
        hd.1 hd.2 hA hB hn'
    simp [fy,fv,h1.1,h1.2]
  · intro hne
    obtain ⟨hy,hv⟩ := mul_ne_zero_iff.mp hne
    have hA : A 1 d≠0 := by rw [ha1]; exact mul_ne_zero hv hd.1
    have hB : B d 1≠0 := by rw [hb1]; exact mul_ne_zero hy hd.2
    have h2 : A 2 d=0 ∧ B d 2=0 := by
      by_contra hn
      have hn' : A 2 d≠0 ∨ B d 2≠0 := by
        by_cases ha : A 2 d=0
        · exact Or.inr (fun hb=>hn ⟨ha,hb⟩)
        · exact Or.inl ha
      exact two_active_third_impossible A B T.noSerial T.viable
        (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
        hd.1 hd.2 hA hB hn'
    simp [fx,fu,h2.1,h2.2]

theorem exists_last : ∃ d, lastActive A B d := by
  by_contra hn
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 2 2) T.prod
  change (∑ d : J,A 2 d*B d 2)=1 at hh
  have hz (d : J) : A 2 d*B d 2=0 := by
    by_contra hd
    exact hn ⟨d,(mul_ne_zero_iff.mp hd).1,(mul_ne_zero_iff.mp hd).2⟩
  rw [Finset.sum_eq_zero (fun d _=>hz d)] at hh
  exact one_ne_zero hh.symm

theorem exists_first : ∃ d, firstActive A B d := by
  by_contra hn
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) K=>M 0 0) T.prod
  change (∑ d : J,A 0 d*B d 0)=1 at hh
  have hz (d : J) : A 0 d*B d 0=0 := by
    by_contra hd
    exact hn ⟨d,(mul_ne_zero_iff.mp hd).1,(mul_ne_zero_iff.mp hd).2⟩
  rw [Finset.sum_eq_zero (fun d _=>hz d)] at hh
  exact one_ne_zero hh.symm

end TriFrame
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.TriFrame.last_type
#print axioms SerialFour.CharThree.TriFrame.first_type
