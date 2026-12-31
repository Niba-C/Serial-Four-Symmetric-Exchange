import SafeSerialFour.PairChartSymmetry

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type*} [Field K]

namespace PairData

variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

theorem multiple_reach_contradiction
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (h1 : Off01 U V 1) (h2 : Off01 U V 2) (h3 : Off10 U V 3)
    (htri : (U*V) 0 1 = 0 ∨ (U*V) 1 0 = 0)
    (hdet : (U*V).det ≠ 0) (hreach : C.Reach 0 1)
    (hcenter : ∀ i j, C.Reach i j → i=0∨j=0) : False := by
  have hdiag : (U*V) 0 0 * (U*V) 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two] at hdet
    rcases htri with h | h
    · simpa [h] using hdet
    · simpa [h] using hdet
  obtain ⟨h00,h11⟩ := mul_ne_zero_iff.mp hdiag
  have h00' : U 0 0 * V 0 0 ≠ 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,h1.2.2.1,h2.2.2.1,h3.1] using h00
  have h11' : U 1 0 * V 0 1 ≠ 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,h1.2.1,h2.2.1,h3.2.2.2] using h11
  have hc1 := compatible_of_cross ⟨(mul_ne_zero_iff.mp h11').1,(mul_ne_zero_iff.mp h00').2⟩ h1
  have hc2 := compatible_of_cross ⟨(mul_ne_zero_iff.mp h11').1,(mul_ne_zero_iff.mp h00').2⟩ h2
  have hw23 := (hcomp 2 3 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr hc1
  have hw13 := (hcomp 1 3 0 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mpr hc2
  have hn1 : ¬ C.Active 1 := by
    intro h
    have hh := hcenter 1 3 ⟨hw13,Or.inl h⟩
    omega
  have hn3 : ¬ C.Active 3 := by
    intro h
    have hh := hcenter 2 3 ⟨hw23,Or.inr h⟩
    omega
  have hact0 := hreach.2.resolve_right hn1
  obtain ⟨ha3,hb3⟩ := notActive_iff.mp hn3
  have contradiction (x y : Fin 4 → K) (hx : U.mulVec x = 0)
      (hy : Matrix.vecMul y V = 0) (hn : x 0*y 0 ≠ 0) (hz : x 3*y 3 = 0) : False := by
    have hxc := congrFun hx 1
    have hyc := congrFun hy 0
    have hxk : U 1 0*x 0+U 1 3*x 3 = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,h1.2.1,h2.2.1] using hxc
    have hyk : y 0*V 0 0+y 3*V 3 0 = 0 := by
      simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_four,h1.2.2.1,h2.2.2.1] using hyc
    obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp hn
    have hx3 : x 3 ≠ 0 := by
      intro he
      exact mul_ne_zero (mul_ne_zero_iff.mp h11').1 hx0 (by simpa [he] using hxk)
    have hy3 : y 3 ≠ 0 := by
      intro he
      exact mul_ne_zero hy0 (mul_ne_zero_iff.mp h00').2 (by simpa [he] using hyk)
    exact mul_ne_zero hx3 hy3 hz
  rcases hact0 with ha | hb
  · exact contradiction C.a C.b hker.1 hker.2.2.1 ha ha3
  · exact contradiction C.c C.d hker.2.1 hker.2.2.2 hb hb3

theorem off01_not_off10 {e : Fin 4} (h : Off01 U V e) : ¬ Off10 U V e :=
  fun hh => h.1 hh.1

/-- A permutation realizing any four distinct row labels. -/
theorem exists_perm_four (r s t u : Fin 4)
    (hrs : r≠s) (hrt : r≠t) (hru : r≠u)
    (hst : s≠t) (hsu : s≠u) (htu : t≠u) :
    ∃ e : Equiv.Perm (Fin 4), e 0=r ∧ e 1=s ∧ e 2=t ∧ e 3=u := by
  let f : Fin 4 → Fin 4 := ![r,s,t,u]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    all_goals first | exact False.elim (hrs h) | exact False.elim (hrs h.symm) |
      exact False.elim (hrt h) | exact False.elim (hrt h.symm) |
      exact False.elim (hru h) | exact False.elim (hru h.symm) |
      exact False.elim (hst h) | exact False.elim (hst h.symm) |
      exact False.elim (hsu h) | exact False.elim (hsu h.symm) |
      exact False.elim (htu h) | exact False.elim (htu h.symm)
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,rfl,rfl,rfl,rfl⟩

theorem exists_fourth (r s t : Fin 4) (hrs : r≠s) (hrt : r≠t) (hst : s≠t) :
    ∃ u : Fin 4, r≠u ∧ s≠u ∧ t≠u := by
  classical
  have hc : ({r,s,t}:Finset (Fin 4)).card = 3 := by simp [hrs,hrt,hst]
  obtain ⟨u,hu⟩ : ∃ u : Fin 4, u∉({r,s,t}:Finset (Fin 4)) := by
    by_contra h
    push_neg at h
    have he : ({r,s,t}:Finset (Fin 4)) = Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ,Fintype.card_fin] at hc
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  exact ⟨u,Ne.symm hu.1,Ne.symm hu.2.1,Ne.symm hu.2.2⟩

theorem exists_complement_pair (r s : Fin 4) (hrs : r≠s) :
    ∃ t u : Fin 4, r≠t ∧ r≠u ∧ s≠t ∧ s≠u ∧ t≠u := by
  classical
  have hc : ({r,s}:Finset (Fin 4)).card = 2 := by simp [hrs]
  obtain ⟨t,ht⟩ : ∃ t : Fin 4, t∉({r,s}:Finset (Fin 4)) := by
    by_contra h
    push_neg at h
    have he : ({r,s}:Finset (Fin 4)) = Finset.univ := Finset.eq_univ_of_forall h
    rw [he,Finset.card_univ,Fintype.card_fin] at hc
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  obtain ⟨u,hru,hsu,htu⟩ := exists_fourth r s t hrs (Ne.symm ht.1) (Ne.symm ht.2)
  exact ⟨t,u,Ne.symm ht.1,hru,Ne.symm ht.2,hsu,htu⟩

/-- Every reached pair includes the same center, and opposite external units
are assigned to its complement. Under a nonsingular triangular sum, there
cannot be two different reachable row pairs. -/
theorem unique_reach_of_center {r s : Fin 4}
    (hker : C.Kernel U V) (hcomp : C.Complements U V)
    (htri : (U*V) 0 1 = 0 ∨ (U*V) 1 0 = 0)
    (hdet : (U*V).det ≠ 0) (hr : C.Reach r s)
    (hcenter : ∀ i j, C.Reach i j → i=r∨j=r)
    (hoff : ∀ i j k l, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      C.Reach i j → (Off01 U V k ∧ Off10 U V l) ∨ (Off10 U V k ∧ Off01 U V l)) :
    ∀ i j, C.Reach i j → (i=r∧j=s)∨(i=s∧j=r) := by
  have hrs := reach_ne hr
  have noOther (t : Fin 4) (ht : C.Reach r t) : t = s := by
    by_contra hts
    have hrt := reach_ne ht
    obtain ⟨u,hru,hsu,htu⟩ := exists_fourth r s t hrs hrt (Ne.symm hts)
    obtain ⟨e,he0,he1,he2,he3⟩ :=
      exists_perm_four r s t u hrs hrt hru (Ne.symm hts) hsu htu
    have hR := hoff r s t u hrs hrt hru (Ne.symm hts) hsu htu hr
    have hT := hoff r t s u hrt hrs hru hts htu hsu ht
    have hk := perm_kernel hker e
    have hc := perm_complements hcomp e
    have htr : (permU U e*permV V e) 0 1=0 ∨ (permU U e*permV V e) 1 0=0 := by
      simpa only [perm_mul] using htri
    have hd : (permU U e*permV V e).det ≠ 0 := by simpa only [perm_mul] using hdet
    have hreach : (C.rowPerm e).Reach 0 1 := by simpa [he0,he1] using hr
    have hcen (i j) (hh : (C.rowPerm e).Reach i j) : i=0∨j=0 := by
      rcases hcenter (e i) (e j) (by simpa using hh) with hh | hh
      · exact Or.inl (e.injective (hh.trans he0.symm))
      · exact Or.inr (e.injective (hh.trans he0.symm))
    rcases hR with ⟨ht01,hu10⟩ | ⟨ht10,hu01⟩
    · have hs01 : Off01 U V s := by
        rcases hT with hh | hh
        · exact hh.1
        · exact False.elim (off01_not_off10 hh.2 hu10)
      apply multiple_reach_contradiction hk hc
        (h1 := by simpa [Off01,permU,permV,he1] using hs01)
        (h2 := by simpa [Off01,permU,permV,he2] using ht01)
        (h3 := by simpa [Off10,permU,permV,he3] using hu10)
        htr hd hreach hcen
    · have hs10 : Off10 U V s := by
        rcases hT with hh | hh
        · exact False.elim (off01_not_off10 hu01 hh.2)
        · exact hh.1
      have hh1 : Off10 (permU U e) (permV V e) 1 := by simpa [Off10,permU,permV,he1] using hs10
      have hh2 : Off10 (permU U e) (permV V e) 2 := by simpa [Off10,permU,permV,he2] using ht10
      have hh3 : Off01 (permU U e) (permV V e) 3 := by simpa [Off01,permU,permV,he3] using hu01
      have htr' : (axisU (permU U e)*axisV (permV V e)) 0 1=0 ∨
          (axisU (permU U e)*axisV (permV V e)) 1 0=0 := by simpa [axis_mul,or_comm] using htr
      have hd' : (axisU (permU U e)*axisV (permV V e)).det ≠ 0 := by simpa [axis_det] using hd
      exact multiple_reach_contradiction (axis_kernel hk) (axis_complements hc)
        (axis_off01 hh1) (axis_off01 hh2) (axis_off10 hh3) htr' hd' hreach hcen
  intro i j hh
  rcases hcenter i j hh with h | h
  · subst i
    exact Or.inl ⟨rfl,noOther j hh⟩
  · subst j
    exact Or.inr ⟨noOther i (reach_symm.mp hh),rfl⟩

end PairData
end
end SafeSerialFour

#print axioms SafeSerialFour.PairData.multiple_reach_contradiction
#print axioms SafeSerialFour.PairData.unique_reach_of_center
