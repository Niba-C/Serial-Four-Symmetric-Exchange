import SerialFour.SingletonTypeLists
import SerialFour.FinalPartnerCancel

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Actual recovered geometry, not a characteristic surrogate. Every
field describes a literal previously proved theorem on the same A,B.
The mixedPartner field is the new characteristic-three existence theorem
(which cannot be obtained from a nonzero scalar3). -/
structure SingletonFacts (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop where
  activePairZero : ∀ g d : J, IsActive A B g → IsActive A B d → pairTerm (B*A) g d = 0
  columnCross : ∀ {g d : J} {i : Fin 4}, A i g*B g i≠0 →
    pairTerm (B*A) g d≠0 → B d i≠0 → ∃ j, CenterColumnPartner A B g d i j
  rowCross : ∀ {g d : J} {i : Fin 4}, A i g*B g i≠0 →
    pairTerm (B*A) g d≠0 → A i d≠0 → ∃ j, CenterColumnPartner B.transpose A.transpose g d i j
  columnCancel : ∀ {g d : J} {i : Fin 4}, A i g*B g i≠0 →
    pairTerm (B*A) g d≠0 → B d i≠0 →
    ∃ v : Fin 4, v≠i ∧ A i g*B d i+A v g*B d v=0
  mixedPartner : ∀ g : J, (B*A) g g≠0 → ∃ d : J, pairTerm (B*A) g d≠0

theorem Chosen.partner_inactive_c3
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i : Fin 4) (d : J)
    (mixed : pairTerm (B*A) (n i) d≠0) : ∀ k,A k d*B d k=0 := by
  intro k
  by_contra act
  exact mixed (F.activePairZero (n i) d
    ⟨i,(mul_ne_zero_iff.mp (C.active_at i)).1,(mul_ne_zero_iff.mp (C.active_at i)).2⟩
    ⟨k,(mul_ne_zero_iff.mp act).1,(mul_ne_zero_iff.mp act).2⟩)

theorem Chosen.exists_partner_c3
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i : Fin 4) :
    ∃ d : J,pairTerm (B*A) (n i) d≠0 ∧ (∀ k,A k d*B d k=0) := by
  obtain ⟨d,mixed⟩ := F.mixedPartner (n i) (C.n_trace_nonzero i)
  exact ⟨d,mixed,C.partner_inactive_c3 F i d mixed⟩
theorem Chosen.center_col_Tzero_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {z : Fin 4→K}
    {f : Fin 4→Fin 4} {n : Fin 4→J} (C : Chosen A B z f n)
    (F : SingletonFacts A B) (i : Fin 4) (d : J) (ai : A i d≠0) :
    pairTerm (B*A) (n i) d=0 := by
  by_contra bad
  obtain ⟨j,H⟩ := F.rowCross (C.active_at i) bad ai
  have ex : ∀ i j k : Fin 4,∃ l : Fin 4,l≠i∧l≠j∧l≠k := by decide
  obtain ⟨l,li,lj,lk⟩ := ex i j (f i)
  have nz : B (n i) l≠0 := (H.gRest l li lj).1
  exact nz (C.B_zero_away i l li lk)

theorem Chosen.center_row_Tsupport_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {z : Fin 4→K}
    {f : Fin 4→Fin 4} {n : Fin 4→J} (C : Chosen A B z f n)
    (F : SingletonFacts A B) (i : Fin 4) (d : J)
    (mixed : pairTerm (B*A) (n i) d≠0) (bi : B d i≠0) :
    CenterColumnPartner A B (n i) d i (f i) := by
  obtain ⟨j,H⟩ := F.columnCross (C.active_at i) mixed bi
  have e : j=f i := (C.A_zero i j).mp H.gAj
  exact e ▸ H

theorem Chosen.beta_zero_at_supported_col_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    (j : Fin 4) (aj : A j d≠0) (diff : A j d-A (f j) d≠0) :
    beta z (B d) (f j)=0 := by
  by_contra nz
  exact ((C.mixed_iff j d inactive).mpr ⟨diff,nz⟩) (C.center_col_Tzero_c3 F j d aj)

theorem Chosen.no_target_at_row_if_missing_other_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    {j k i : Fin 4} (ji : j≠i) (aj : A j d≠0) (bk : B d k≠0)
    (bi : B d i=0) (bt : beta z (B d) j≠0) :
    f k≠j := by
  intro eq
  have ak := (mul_eq_zero.mp (inactive k)).resolve_right bk
  have diff : A k d-A (f k) d≠0 := by rw [ak,eq,zero_sub]; exact neg_ne_zero.mpr aj
  have bn : beta z (B d) (f k)≠0 := eq.symm ▸ bt
  have mixed := (C.mixed_iff k d inactive).mpr ⟨diff,bn⟩
  have H := C.center_row_Tsupport_c3 F k d mixed bk
  exact H.dRest i (by rw [eq]; exact ji.symm) bi

/-- If a nonzero pair is centered at i and its partner row vanishes there,
both partner factors vanish there except that the column at f(i) is nonzero. -/
theorem Chosen.partner_basic_c3 
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (F : SingletonFacts A B) (i : Fin 4) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    (mixed : pairTerm (B*A) (n i) d≠0) :
    A i d=0 ∧ A (f i) d≠0 ∧ B d (f i)=0 ∧ beta z (B d) (f i)≠0 := by
  have ai : A i d=0 := by
    by_contra nz
    exact mixed (C.center_col_Tzero_c3 F i d nz)
  obtain ⟨diff,bt⟩ := (C.mixed_iff i d inactive).mp mixed
  have aj : A (f i) d≠0 := by
    rw [ai,zero_sub,neg_ne_zero] at diff
    exact diff
  exact ⟨ai,aj,(mul_eq_zero.mp (inactive (f i))).resolve_left aj,bt⟩


#print axioms Chosen.center_col_Tzero_c3
#print axioms Chosen.center_row_Tsupport_c3
#print axioms Chosen.exists_partner_c3
#print axioms Chosen.partner_basic_c3
end
end SerialFour.FinalCert
