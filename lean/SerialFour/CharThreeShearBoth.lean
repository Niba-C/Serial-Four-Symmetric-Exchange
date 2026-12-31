import SerialFour.CharThreeShearBase

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}
namespace ZeroStart
variable (H : ZeroStart A B)
include H

theorem exists_activeZero : ∃ g, ActiveZero A B g := by
  by_contra hn
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) H.identity
  change (∑ d : J, A 0 d*B d 0) = (1:K) at hh
  have hz : ∀ d : J, A 0 d * B d 0 = 0 := by
    intro d
    by_contra hd
    exact hn ⟨d,(mul_ne_zero_iff.mp hd).1,(mul_ne_zero_iff.mp hd).2⟩
  rw [Finset.sum_eq_zero (fun d _ => hz d)] at hh
  exact one_ne_zero hh.symm

theorem activeWeight_zero {g : J} (hg : ¬ActiveZero A B g) :
    A 0 g * B g 0 = 0 := by
  by_contra hh
  exact hg ⟨(mul_ne_zero_iff.mp hh).1,(mul_ne_zero_iff.mp hh).2⟩

theorem inactive_col_supplier {i : Fin 2} {g : J}
    (hg : ActiveZero A B g) (hi : ax A g i*bx B g i = -1)
    (hAll : ∀ e, ActiveZero A B e → ax A e i*bx B e i = -1) :
    ∃ e, ¬ActiveZero A B e ∧ A i.succ e ≠ 0 ∧ B e 0 ≠ 0 := by
  have hax : ax A g i ≠ 0 := by intro h; rw [h,zero_mul] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  by_contra hn
  have ht (e : J) : A i.succ e*B e 0 = ax A g i*(A 0 e*B e 0) := by
    by_cases he : ActiveZero A B e
    · rw [←H.ax_mul he i,(H.same_comp hg he hi (hAll e he)).1]
      ring
    · rw [H.activeWeight_zero he,mul_zero]
      by_contra hz
      exact hn ⟨e,he,(mul_ne_zero_iff.mp hz).1,(mul_ne_zero_iff.mp hz).2⟩
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M i.succ 0) H.identity
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) H.identity
  change (∑ e : J, A i.succ e*B e 0) = (1 : Matrix (Fin 3) (Fin 3) K) i.succ 0 at h1
  change (∑ e : J, A 0 e*B e 0) = (1:K) at h2
  rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)] at h1
  simp_rw [ht] at h1
  rw [←Finset.mul_sum,h2,mul_one] at h1
  exact hax h1

theorem inactive_row_supplier {i : Fin 2} {g : J}
    (hg : ActiveZero A B g) (hi : ax A g i*bx B g i = -1)
    (hAll : ∀ e, ActiveZero A B e → ax A e i*bx B e i = -1) :
    ∃ e, ¬ActiveZero A B e ∧ A 0 e ≠ 0 ∧ B e i.succ ≠ 0 := by
  have hbx : bx B g i ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  by_contra hn
  have ht (e : J) : A 0 e*B e i.succ = bx B g i*(A 0 e*B e 0) := by
    by_cases he : ActiveZero A B e
    · rw [←H.bx_mul he i,(H.same_comp hg he hi (hAll e he)).2]
      ring
    · rw [H.activeWeight_zero he,mul_zero]
      by_contra hz
      exact hn ⟨e,he,(mul_ne_zero_iff.mp hz).1,(mul_ne_zero_iff.mp hz).2⟩
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 i.succ) H.identity
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) H.identity
  change (∑ e : J, A 0 e*B e i.succ) = (1 : Matrix (Fin 3) (Fin 3) K) 0 i.succ at h1
  change (∑ e : J, A 0 e*B e 0) = (1:K) at h2
  rw [Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero i))] at h1
  simp_rw [ht] at h1
  rw [←Finset.mul_sum,h2,mul_one] at h1
  exact hbx h1

theorem trace_two_other {i j : Fin 2} (hij : i≠j) (e : J)
    (hz : A 0 e * B e 0 = 0) :
    A i.succ e*B e i.succ + A j.succ e*B e j.succ = 0 := by
  have ht := H.trace e
  rw [donorTrace,Fin.sum_univ_three,hz,zero_add] at ht
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change A 1 e*B e 1 + A 2 e*B e 2 = 0
    exact ht
  · change A 2 e*B e 2 + A 1 e*B e 1 = 0
    linear_combination ht
  · exact False.elim (hij rfl)

theorem no_single_comp {g : J} (hg : ActiveZero A B g) {i : Fin 2}
    (hi : ax A g i*bx B g i = -1)
    (hAll : ∀ e, ActiveZero A B e → ax A e i*bx B e i = -1) : False := by
  let j : Fin 2 := if i=0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have haj : ax A g j*bx B g j = 0 := H.comp_other hg hij hi
  have hai : ax A g i ≠ 0 := by intro h; rw [h,zero_mul] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  have hbi : bx B g i ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  obtain ⟨e,he,heA,heB0⟩ := H.inactive_col_supplier hg hi hAll
  have heA0 : A 0 e = 0 := by by_contra hh; exact he ⟨hh,heB0⟩
  have heBi := H.comp_inactive hg hi e
  rw [heA0,mul_zero,sub_zero] at heBi
  have heB_eq := sub_eq_zero.mp ((mul_eq_zero.mp heBi).resolve_left heA)
  have heB : B e i.succ ≠ 0 := by rw [heB_eq]; exact mul_ne_zero heB0 hbi
  have heTrace := H.trace_two_other hij e (H.activeWeight_zero he)
  have heOther : A j.succ e*B e j.succ ≠ 0 := by
    intro hz
    rw [hz,add_zero] at heTrace
    exact mul_ne_zero heA heB heTrace
  obtain ⟨heAj,heBj⟩ := mul_ne_zero_iff.mp heOther
  have hPureCol : ∀ k : Fin 2, A k.succ e - ax A g k*A 0 e ≠ 0 := by
    intro k
    rw [heA0,mul_zero,sub_zero]
    by_cases hk : k=i
    · simpa [hk] using heA
    · have hk' : k=j := by fin_cases k <;> fin_cases i <;> simp_all [j]
      simpa [hk'] using heAj
  have heBjEq := sub_eq_zero.mp (H.pure_or_zero_col hg (hPureCol 0) (hPureCol 1) j)
  have hbj : bx B g j ≠ 0 := by
    intro hz
    exact heBj (by rw [heBjEq,hz,mul_zero])
  obtain ⟨f,hf,hfA0,hfB⟩ := H.inactive_row_supplier hg hi hAll
  have hfB0 : B f 0 = 0 := by by_contra hh; exact hf ⟨hfA0,hh⟩
  have hfAi := H.comp_inactive hg hi f
  rw [hfB0,zero_mul,sub_zero] at hfAi
  have hfA_eq := sub_eq_zero.mp ((mul_eq_zero.mp hfAi).resolve_right hfB)
  have hfA : A i.succ f ≠ 0 := by rw [hfA_eq]; exact mul_ne_zero hai hfA0
  have hfTrace := H.trace_two_other hij f (H.activeWeight_zero hf)
  have hfOther : A j.succ f*B f j.succ ≠ 0 := by
    intro hz
    rw [hz,add_zero] at hfTrace
    exact mul_ne_zero hfA hfB hfTrace
  obtain ⟨hfAj,hfBj⟩ := mul_ne_zero_iff.mp hfOther
  have hPureRow : ∀ k : Fin 2, B f k.succ - B f 0*bx B g k ≠ 0 := by
    intro k
    rw [hfB0,zero_mul,sub_zero]
    by_cases hk : k=i
    · simpa [hk] using hfB
    · have hk' : k=j := by fin_cases k <;> fin_cases i <;> simp_all [j]
      simpa [hk'] using hfBj
  have hfAjEq := sub_eq_zero.mp (H.pure_or_zero_row hg (hPureRow 0) (hPureRow 1) j)
  have haj' : ax A g j ≠ 0 := by
    intro hz
    exact hfAj (by rw [hfAjEq,hz,zero_mul])
  exact mul_ne_zero haj' hbj haj

theorem both_comp : ∃ g e, ActiveZero A B g ∧ ActiveZero A B e ∧
    ax A g 0*bx B g 0 = -1 ∧ ax A e 1*bx B e 1 = -1 := by
  obtain ⟨g,hg⟩ := H.exists_activeZero
  rcases H.comp hg with hp|hp
  · by_contra hn
    have hAll : ∀ e, ActiveZero A B e → ax A e 0*bx B e 0 = -1 := by
      intro e he
      rcases H.comp he with hh|hh
      · exact hh.1
      · exact False.elim (hn ⟨g,e,hg,he,hp.1,hh.2⟩)
    exact H.no_single_comp hg hp.1 hAll
  · by_contra hn
    have hAll : ∀ e, ActiveZero A B e → ax A e 1*bx B e 1 = -1 := by
      intro e he
      rcases H.comp he with hh|hh
      · exact False.elim (hn ⟨e,g,he,hg,hh.1,hp.2⟩)
      · exact hh.2
    exact H.no_single_comp hg hp.2 hAll

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.both_comp
