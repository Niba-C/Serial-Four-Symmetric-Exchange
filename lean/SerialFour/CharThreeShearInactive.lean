import SerialFour.CharThreeShearTranspose

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K}

namespace ZeroStart
variable (H : ZeroStart A B)
include H

/-- A bilateral donor with only the row-zero row entry has both
remaining column entries nonzero. -/
theorem row_only_dense {e : J} (ha0 : A 0 e=0) (hb0 : B e 0≠0)
    (he : IsBilateral A B e) : ∀ i : Fin 2, A i.succ e≠0 := by
  obtain ⟨g,h,hg,hh,hgC,hhC⟩ := H.both_comp
  obtain ⟨r,hr⟩ := he.1
  have supply (i : Fin 2) : ∃ d, ActiveZero A B d ∧ ax A d i*bx B d i = -1 := by
    fin_cases i
    · exact ⟨g,hg,hgC⟩
    · exact ⟨h,hh,hhC⟩
  have step {i j : Fin 2} (hij : i≠j) (hi : A i.succ e≠0) : A j.succ e≠0 := by
    obtain ⟨d,hd,hdi⟩ := supply i
    have hb : bx B d i≠0 := by
      intro hz
      rw [hz,mul_zero] at hdi
      exact (neg_ne_zero.mpr one_ne_zero) hdi.symm
    have hz := H.comp_inactive hd hdi e
    rw [ha0,mul_zero,sub_zero] at hz
    have hB := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)
    have hBi : B e i.succ≠0 := by rw [hB]; exact mul_ne_zero hb0 hb
    have ht := H.trace_two_other hij e (by rw [ha0,zero_mul])
    intro hn
    rw [hn,zero_mul,add_zero] at ht
    exact mul_ne_zero hi hBi ht
  intro i
  by_cases h : A i.succ e=0
  · exfalso
    have hOther : ∃ j : Fin 2, j≠i ∧ A j.succ e≠0 := by
      fin_cases r
      · exact False.elim (hr ha0)
      · refine ⟨0,?_,hr⟩
        intro h'
        exact hr (by rw [←h'] at h; exact h)
      · refine ⟨1,?_,hr⟩
        intro h'
        exact hr (by rw [←h'] at h; exact h)
    obtain ⟨j,hji,hj⟩ := hOther
    exact step hji hj h
  · exact h

theorem col_only_dense {e : J} (ha0 : A 0 e≠0) (hb0 : B e 0=0)
    (he : IsBilateral A B e) : ∀ i : Fin 2, B e i.succ≠0 :=
  H.transpose.row_only_dense hb0 ha0 ⟨he.2,he.1⟩

theorem no_row_only (x v y w : K) (T : FourTypes A B x v y w)
    {e : J} (ha0 : A 0 e=0) (hb0 : B e 0≠0) (he : IsBilateral A B e) : False := by
  have hdense := H.row_only_dense ha0 hb0 he
  have hRows (d : J) (hd : ActiveZero A B d) (i : Fin 2) :
      B e i.succ = B e 0*bx B d i := by
    apply sub_eq_zero.mp
    apply H.pure_or_zero_col hd
    · simpa [ha0] using hdense 0
    · simpa [ha0] using hdense 1
  have hSame (d f : J) (hd : ActiveZero A B d) (hf : ActiveZero A B f) (i : Fin 2) :
      bx B d i=bx B f i := by
    apply mul_left_cancel₀ hb0
    rw [←hRows d hd i,←hRows f hf i]
  obtain ⟨d,hd⟩ : ∃ d, shapeA A B x v y w d := by
    obtain ⟨d,hd|hd⟩ := T.first
    · exact ⟨d,hd⟩
    · obtain ⟨f,hf|hf⟩ := T.second
      · have hh := hSame d f hd.1 hf.1 1
        rw [hd.2.2.2.2,hf.2.2.2.2] at hh
        exact False.elim (T.wn hh.symm)
      · have hh := hSame d f hd.1 hf.1 1
        rw [hd.2.2.2.2,hf.2.2.2.2] at hh
        exact False.elim (T.wn hh.symm)
  obtain ⟨f,hf⟩ : ∃ f, shapeD A B x v y w f := by
    obtain ⟨f,hf|hf⟩ := T.second
    · have hh := hSame d f hd.1 hf.1 0
      rw [hd.2.2.2.1,hf.2.2.2.1] at hh
      exact False.elim (T.yn hh)
    · exact ⟨f,hf⟩
  have hNoCol (p : J) (hpA : A 0 p≠0) (hpB : B p 0=0)
      (hp : IsBilateral A B p) : False := by
    have hDense := H.col_only_dense hpA hpB hp
    have hA (q : J) (hq : ActiveZero A B q) :
        A (1:Fin 3) p = ax A q 0 * A 0 p := by
      apply sub_eq_zero.mp
      refine H.pure_or_zero_row (e:=p) hq ?_ ?_ (0:Fin 2)
      · simpa [hpB] using hDense 0
      · simpa [hpB] using hDense 1
    have hh : ax A d 0 * A 0 p = ax A f 0 * A 0 p :=
      (hA d hd.1).symm.trans (hA f hf.1)
    rw [hd.2.1,hf.2.1,zero_mul] at hh
    exact mul_ne_zero T.xn hpA hh
  have hEq (p : J) : A 0 p * B p 1 = y*(A 0 p * B p 0) := by
    by_cases hp : ActiveZero A B p
    · have hbx := hSame p d hp hd.1 0
      rw [hd.2.2.2.1] at hbx
      have hh := H.bx_mul hp 0
      rw [hbx] at hh
      change y * B p 0 = B p 1 at hh
      rw [←hh]
      ring
    · rw [H.activeWeight_zero hp,mul_zero]
      by_contra hz
      obtain ⟨hpA,hpB1⟩ := mul_ne_zero_iff.mp hz
      have hpB0 : B p 0=0 := by by_contra hh; exact hp ⟨hpA,hh⟩
      exact hNoCol p hpA hpB0 ⟨⟨0,hpA⟩,⟨1,hpB1⟩⟩
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 1) H.identity
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) H.identity
  change (∑ p : J, A 0 p * B p 1) = 0 at h1
  change (∑ p : J, A 0 p * B p 0) = 1 at h2
  simp_rw [hEq] at h1
  rw [←Finset.mul_sum,h2,mul_one] at h1
  exact T.yn h1

theorem inactive_both_zero (x v y w : K) (T : FourTypes A B x v y w)
    {e : J} (hn : ¬ActiveZero A B e) (he : IsBilateral A B e) :
    A 0 e=0 ∧ B e 0=0 := by
  constructor
  · by_contra hA
    have hB : B e 0=0 := by by_contra hB; exact hn ⟨hA,hB⟩
    exact H.transpose.no_row_only y w x v T.transpose hB hA ⟨he.2,he.1⟩
  · by_contra hB
    have hA : A 0 e=0 := by by_contra hA; exact hn ⟨hA,hB⟩
    exact H.no_row_only x v y w T hA hB he

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.inactive_both_zero
