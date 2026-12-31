import SafeSerialFour.SafeCharFour
import SafeSerialFour.OmittedSpan
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type} [Field K]

theorem fin3_exhaust (i j r : Fin 3) (hij : i≠j) (hir : i≠r) (hjr : j≠r) :
    ∀ t : Fin 3,t=i∨t=j∨t=r := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> intro t <;> fin_cases t <;> simp_all

theorem omitted_pure_column_on_third {A B : Matrix (Fin 3) (Fin 3) K}
    (hB : B.det≠0) (hNo : NoLocalReach A B)
    {i j r g p : Fin 3} (hij : i≠j) (hir : i≠r) (hjr : j≠r)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0)
    (inactive : ∀ t,A t p*B p t=0) (ar : A r p≠0) :
    A i p=0 ∧ A j p=0 := by
  have br := (mul_eq_zero.mp (inactive r)).resolve_left ar
  have test (a b : Fin 3)
      (hall : ∀ t : Fin 3,t=a∨t=b∨t=r)
      (ha : A a g*B g a≠0) (hb : A b g*B g b≠0) : A a p=0 := by
    by_contra an
    have ba := (mul_eq_zero.mp (inactive a)).resolve_left an
    have bb : B p b≠0 := by
      intro bz
      apply hB (Matrix.det_eq_zero_of_row_eq_zero p ?_)
      intro t
      rcases hall t with e|e|e
      · exact e.symm ▸ ba
      · exact e.symm ▸ bz
      · exact e.symm ▸ br
    have ab := (mul_eq_zero.mp (inactive b)).resolve_right bb
    have ma : minorA3 A a b g p≠0 := by
      simp [minorA3,ab,an,(mul_ne_zero_iff.mp hb).1]
    have mb : minorB3 B a b g p≠0 := by
      simp [minorB3,ba,bb,(mul_ne_zero_iff.mp ha).2]
    exact mul_ne_zero ma mb (noLocal_product hNo (Or.inl ha))
  exact ⟨test i j (fin3_exhaust i j r hij hir hjr) hi hj,
    test j i (fin3_exhaust j i r hij.symm hjr hir) hj hi⟩

theorem omitted_two_active_no_commonA [SafeCharFour K]
    (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    {i j r g p q : Fin 3} (hij : i≠j) (hir : i≠r) (hjr : j≠r)
    (hpq : p≠q) (hpg : p≠g) (hqg : q≠g)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0)
    (inP : ∀ t,A t p*B p t=0) (inQ : ∀ t,A t q*B q t=0) :
    ∀ t,A t p=0∨A t q=0 := by
  have hz : A r g=0∧B g r=0 := by
    by_contra nn
    have nz : A r g≠0∨B g r≠0 := by tauto
    obtain ⟨a,b,d,hR⟩ := dense_local3_reach_two A B hA hB hij hir hjr hi hj nz
    exact hNo a b g d hR
  have Arow : ∃ e,A r e≠0 := by
    by_contra! no
    exact hA (Matrix.det_eq_zero_of_row_eq_zero r no)
  have Brow : ∃ e,B e r≠0 := by
    by_contra! no
    exact hB (Matrix.det_eq_zero_of_column_eq_zero r no)
  have test {u v : Fin 3} (uv : u≠v) (ug : u≠g) (vg : v≠g)
      (inu : ∀ t,A t u*B u t=0) (inv : ∀ t,A t v*B v t=0)
      (ar : A r u≠0) : ∀ t,A t u=0∨A t v=0 := by
    obtain ⟨e,er⟩ := Brow
    have hall := fin3_exhaust u v g uv ug vg e
    have vr : B v r≠0 := by
      rcases hall with he|he|he
      · exact False.elim (er (he.symm ▸ (mul_eq_zero.mp (inu r)).resolve_left ar))
      · exact he ▸ er
      · exact False.elim (er (he.symm ▸ hz.2))
    have av := (mul_eq_zero.mp (inv r)).resolve_right vr
    obtain ⟨zi,zj⟩ := omitted_pure_column_on_third hB hNo hij hir hjr hi hj inu ar
    intro t
    rcases fin3_exhaust i j r hij hir hjr t with he|he|he
    · exact Or.inl (he.symm ▸ zi)
    · exact Or.inl (he.symm ▸ zj)
    · exact Or.inr (he.symm ▸ av)
  obtain ⟨e,er⟩ := Arow
  rcases fin3_exhaust p q g hpq hpg hqg e with he|he|he
  · exact test hpq hpg hqg inP inQ (he ▸ er)
  · exact fun t=>(test hpq.symm hqg hpg inQ inP (he ▸ er) t).symm
  · exact False.elim (er (he.symm ▸ hz.1))

theorem omitted_two_active_no_common [SafeCharFour K]
    (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det≠0) (hB : B.det≠0) (hNo : NoLocalReach A B)
    {i j r g p q : Fin 3} (hij : i≠j) (hir : i≠r) (hjr : j≠r)
    (hpq : p≠q) (hpg : p≠g) (hqg : q≠g)
    (hi : A i g*B g i≠0) (hj : A j g*B g j≠0)
    (inP : ∀ t,A t p*B p t=0) (inQ : ∀ t,A t q*B q t=0) :
    (∀ t,A t p=0∨A t q=0) ∧ (∀ t,B p t=0∨B q t=0) := by
  refine ⟨omitted_two_active_no_commonA A B hA hB hNo hij hir hjr hpq hpg hqg hi hj inP inQ,?_⟩
  exact omitted_two_active_no_commonA B.transpose A.transpose
    (by simpa using hB) (by simpa using hA) (noLocal_transpose hNo)
    hij hir hjr hpq hpg hqg (by simpa [mul_comm] using hi) (by simpa [mul_comm] using hj)
    (fun t=>by simpa [mul_comm] using inP t) (fun t=>by simpa [mul_comm] using inQ t)

end
end SafeSerialFour
#print axioms SafeSerialFour.omitted_two_active_no_common
