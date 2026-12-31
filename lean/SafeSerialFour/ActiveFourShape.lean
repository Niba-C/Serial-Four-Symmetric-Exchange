import SafeSerialFour.TracedRank
import SafeSerialFour.DetFour

open Matrix
open scoped BigOperators
namespace SafeSerialFour.ActiveFourShape
noncomputable section
variable {K : Type} [Field K]

abbrev Mat4 (K : Type) := Matrix (Fin 4) (Fin 4) K

/-- No nonzero 2-cycle touching a zero diagonal. -/
theorem no_two (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    {a b:Fin 4} (hz:C a a=0) (hab:C a b≠0) : C b a=0 := by
  have h := pairTerm_eq_cross (hp a b)
  rw [hz,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hab

/-- No nonzero directed triangle touching a zero diagonal. -/
theorem no_three (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    (ht:∀ i j k,tripleTerm C i j k=0)
    {a b c:Fin 4} (hz:C a a=0) (hab:C a b≠0) (hbc:C b c≠0) (hca:C c a≠0) : False := by
  have hba := no_two C hp hz hab
  have hac : C a c=0 := by
    have H := pairTerm_eq_cross (hp a c)
    rw [hz,zero_mul] at H
    exact (mul_eq_zero.mp H).resolve_right hca
  have H := ht a b c
  unfold tripleTerm at H
  rw [hz,hba,hac] at H
  simp only [zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,zero_add,add_zero] at H
  exact mul_ne_zero (mul_ne_zero hab hbc) hca H

theorem no_three_any (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    (ht:∀ i j k,tripleTerm C i j k=0)
    {a b c:Fin 4} (hz:C a a=0∨C b b=0∨C c c=0)
    (hab:C a b≠0) (hbc:C b c≠0) (hca:C c a≠0) : False := by
  rcases hz with z|z|z
  · exact no_three C hp ht z hab hbc hca
  · exact no_three C hp ht z hbc hca hab
  · exact no_three C hp ht z hca hab hbc

theorem no_between (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    (ht:∀ i j k,tripleTerm C i j k=0)
    {a b c:Fin 4} (ha:C a a≠0) (hb:C b b=0) (hc:C c c≠0)
    (hab:C a b≠0) (hbc:C b c≠0) : False :=
  no_three C hp ht hb hbc (cross_nonzero_of_traced_pair hc ha (hp c a)).1 hab

/-- A nonzero determinant has a supported permutation term. -/
theorem supported_perm (C:Mat4 K) (hdet:C.det≠0) :
    ∃ e:Equiv.Perm (Fin 4),∀ i,C i (e i)≠0 := by
  classical
  have H : ∃ e:Equiv.Perm (Fin 4),∀ i,C (e i) i≠0 := by
    by_contra! h
    apply hdet
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro e _
    obtain ⟨i,hi⟩ := h e
    have hz : (∏ j : Fin 4, C (e j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hz,smul_zero]
  obtain ⟨e,he⟩ := H
  exact ⟨e.symm,fun i=>by simpa using he (e.symm i)⟩

/-- If all four diagonal entries are nonzero, the traced rectangle
identity makes the whole matrix rank one, hence singular. -/
theorem all_traced_singular (C:Mat4 K) (hn:∀ i,C i i≠0)
    (hp:∀ i j,pairTerm C i j=0) (ht:∀ i j k,tripleTerm C i j k=0) :
    C.det=0 := by
  have he : C=Matrix.vecMulVec (fun i=>C i 0) (fun j=>C 0 j/C 0 0) := by
    ext i j
    change C i j=C i 0*(C 0 j/C 0 0)
    field_simp [hn 0]
    exact traced_rectangle C 0 i j (hn 0) (hn i) (hn j)
      (hp 0 i) (hp 0 j) (hp i j) (ht 0 i j)
  rw [he,Matrix.det_vecMulVec]

/-- A supported permutation has a four-cycle through a zero diagonal. -/
theorem cycle_exists (C:Mat4 K) (hdet:C.det≠0)
    (hp:∀ i j,pairTerm C i j=0) (ht:∀ i j k,tripleTerm C i j k=0) :
    ∃ e:Equiv.Perm (Fin 4), C (e 0) (e 1)≠0 ∧ C (e 1) (e 2)≠0 ∧
      C (e 2) (e 3)≠0 ∧ C (e 3) (e 0)≠0 := by
  have hz : ∃ a,C a a=0 := by
    by_contra! h
    exact hdet (all_traced_singular C h hp ht)
  obtain ⟨a,ha⟩ := hz
  obtain ⟨e,he⟩ := supported_perm C hdet
  let b:=e a
  let c:=e b
  let d:=e c
  have hab:C a b≠0:=he a
  have hbc:C b c≠0:=he b
  have hcd:C c d≠0:=he c
  have hAB:a≠b := by intro eq; apply hab; rw [←eq]; exact ha
  have hAC':a≠c := by
    intro eq
    apply hbc
    rw [←eq]
    exact no_two C hp ha hab
  have hBC:b≠c := fun eq=>hAB (e.injective eq)
  have hAD:a≠d := by
    intro eq
    have hca:C c a≠0 := by rw [eq]; exact hcd
    exact no_three C hp ht ha hab hbc hca
  have hBD:b≠d := fun eq=>hAC' (e.injective eq)
  have hCD:c≠d := fun eq=>hBC (e.injective eq)
  have ed : e d=a := by
    rcases four_exhaust hAB hAC'.symm hBC.symm hAD.symm hBD.symm hCD (e d) with h|h|h|h
    · exact h
    · exact (hAD (e.injective h.symm)).elim
    · exact (hBD (e.injective h.symm)).elim
    · exact (hCD (e.injective h.symm)).elim
  obtain ⟨q,q0,q1,q2,q3⟩ := PairData.exists_perm_four a b c d hAB hAC' hAD hBC hBD hCD
  exact ⟨q,by simpa [q0,q1,q2,q3,ed] using
    (show C a b≠0∧C b c≠0∧C c d≠0∧C d a≠0 from
      ⟨hab,hbc,hcd,by simpa [ed] using he d⟩)⟩

end
end SafeSerialFour.ActiveFourShape

#print axioms SafeSerialFour.ActiveFourShape.cycle_exists
