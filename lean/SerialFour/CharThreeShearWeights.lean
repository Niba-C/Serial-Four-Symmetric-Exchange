import SerialFour.CharThreeShearInactive

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

/-- A linear functional on actual atoms, not a new formal donor. -/
def linWeight (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (r c : Fin 3) (k : K) (d : J) : K :=
  A 0 d*B d 0 - A r d*B d c/k

def shapeWeight (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (s : Fin 4) (d : J) : K :=
  if s=0 then linWeight A B 2 0 v d
  else if s=1 then linWeight A B 0 2 w d
  else if s=2 then linWeight A B 0 1 y d
  else linWeight A B 1 0 x d

def Shape (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (x v y w : K) (s : Fin 4) (d : J) : Prop :=
  if s=0 then shapeA A B x v y w d
  else if s=1 then shapeB A B x v y w d
  else if s=2 then shapeC A B x v y w d
  else shapeD A B x v y w d

def pureE (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (d : J) : Prop :=
  A 0 d=0 ∧ A 1 d=0 ∧ A 2 d≠0 ∧ B d 0=0 ∧ B d 1≠0 ∧ B d 2=0

def pureF (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (d : J) : Prop :=
  A 0 d=0 ∧ A 1 d≠0 ∧ A 2 d=0 ∧ B d 0=0 ∧ B d 1=0 ∧ B d 2≠0

namespace ZeroStart
variable {A : Matrix (Fin 3) J K} {B : Matrix J (Fin 3) K} (H : ZeroStart A B)
include H

theorem inactive_boundary {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (hd : ¬ActiveZero A B d) (i : Fin 3) :
    A i d*B d 0=0 ∧ A 0 d*B d i=0 := by
  constructor
  · by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact hb (H.inactive_both_zero x v y w T hd ⟨⟨i,ha⟩,⟨0,hb⟩⟩).2
  · by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact ha (H.inactive_both_zero x v y w T hd ⟨⟨0,ha⟩,⟨i,hb⟩⟩).1

theorem sum_linWeight (r c : Fin 3) (k : K) (hne : r≠c) :
    (∑ d : J, linWeight A B r c k d)=1 := by
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) H.identity
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M r c) H.identity
  change (∑ d : J,A 0 d*B d 0)=1 at h0
  change (∑ d : J,A r d*B d c)=(1 : Matrix (Fin 3) (Fin 3) K) r c at h1
  simp [Matrix.one_apply,hne] at h1
  unfold linWeight
  rw [Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv,←Finset.sum_mul,h0,h1,zero_mul,sub_zero]

theorem sum_shapeWeight (x v y w : K) (s : Fin 4) :
    (∑ d : J, shapeWeight A B x v y w s d)=1 := by
  fin_cases s
  · simpa [shapeWeight] using H.sum_linWeight 2 0 v (by decide)
  · simpa [shapeWeight] using H.sum_linWeight 0 2 w (by decide)
  · simpa [shapeWeight] using H.sum_linWeight 0 1 y (by decide)
  · simpa [shapeWeight] using H.sum_linWeight 1 0 x (by decide)

theorem actual_entries {d : J} (hd : ActiveZero A B d) :
    A 1 d=ax A d 0*A 0 d ∧ A 2 d=ax A d 1*A 0 d ∧
    B d 1=bx B d 0*B d 0 ∧ B d 2=bx B d 1*B d 0 :=
  ⟨(H.ax_mul hd 0).symm,(H.ax_mul hd 1).symm,(H.bx_mul hd 0).symm,(H.bx_mul hd 1).symm⟩

theorem weight_inactive {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (hd : ¬ActiveZero A B d) (s : Fin 4) :
    shapeWeight A B x v y w s d=0 := by
  have h0 := H.activeWeight_zero hd
  have he1 := (H.inactive_boundary T hd 1).1
  have he2 := (H.inactive_boundary T hd 2).1
  have he3 := (H.inactive_boundary T hd 1).2
  have he4 := (H.inactive_boundary T hd 2).2
  fin_cases s <;> simp [shapeWeight,linWeight,h0,he1,he2,he3,he4]

theorem weights_of_A {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (h : shapeA A B x v y w d) :
    shapeWeight A B x v y w 0 d = A 0 d*B d 0 ∧
    shapeWeight A B x v y w 1 d = 0 ∧
    shapeWeight A B x v y w 2 d = 0 ∧
    shapeWeight A B x v y w 3 d = 0 := by
  have ⟨h1,h2,h3,h4⟩ := H.actual_entries h.1
  rw [h.2.1] at h1
  rw [h.2.2.1,zero_mul] at h2
  rw [h.2.2.2.1] at h3
  rw [h.2.2.2.2] at h4
  constructor
  · simp [shapeWeight,linWeight,h2]
  · constructor
    · simp [shapeWeight,linWeight,h4]
      field_simp [T.wn] <;> ring
    · constructor
      · simp [shapeWeight,linWeight,h3]
        field_simp [T.yn] <;> ring
      · simp [shapeWeight,linWeight,h1]
        field_simp [T.xn] <;> ring

theorem weights_of_B {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (h : shapeB A B x v y w d) :
    shapeWeight A B x v y w 0 d = 0 ∧
    shapeWeight A B x v y w 1 d = A 0 d*B d 0 ∧
    shapeWeight A B x v y w 2 d = 0 ∧
    shapeWeight A B x v y w 3 d = 0 := by
  have ⟨h1,h2,h3,h4⟩ := H.actual_entries h.1
  rw [h.2.1] at h1
  rw [h.2.2.1] at h2
  rw [h.2.2.2.1] at h3
  rw [h.2.2.2.2,zero_mul] at h4
  constructor
  · simp [shapeWeight,linWeight,h2]
    field_simp [T.vn] <;> ring
  · constructor
    · simp [shapeWeight,linWeight,h4]
    · constructor
      · simp [shapeWeight,linWeight,h3]
        field_simp [T.yn] <;> ring
      · simp [shapeWeight,linWeight,h1]
        field_simp [T.xn] <;> ring

theorem weights_of_C {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (h : shapeC A B x v y w d) :
    shapeWeight A B x v y w 0 d = 0 ∧
    shapeWeight A B x v y w 1 d = 0 ∧
    shapeWeight A B x v y w 2 d = A 0 d*B d 0 ∧
    shapeWeight A B x v y w 3 d = 0 := by
  have ⟨h1,h2,h3,h4⟩ := H.actual_entries h.1
  rw [h.2.1] at h1
  rw [h.2.2.1] at h2
  rw [h.2.2.2.1,zero_mul] at h3
  rw [h.2.2.2.2] at h4
  constructor
  · simp [shapeWeight,linWeight,h2]
    field_simp [T.vn] <;> ring
  · constructor
    · simp [shapeWeight,linWeight,h4]
      field_simp [T.wn] <;> ring
    · constructor
      · simp [shapeWeight,linWeight,h3]
      · simp [shapeWeight,linWeight,h1]
        field_simp [T.xn] <;> ring

theorem weights_of_D {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} (h : shapeD A B x v y w d) :
    shapeWeight A B x v y w 0 d = 0 ∧
    shapeWeight A B x v y w 1 d = 0 ∧
    shapeWeight A B x v y w 2 d = 0 ∧
    shapeWeight A B x v y w 3 d = A 0 d*B d 0 := by
  have ⟨h1,h2,h3,h4⟩ := H.actual_entries h.1
  rw [h.2.1,zero_mul] at h1
  rw [h.2.2.1] at h2
  rw [h.2.2.2.1] at h3
  rw [h.2.2.2.2] at h4
  constructor
  · simp [shapeWeight,linWeight,h2]
    field_simp [T.vn] <;> ring
  · constructor
    · simp [shapeWeight,linWeight,h4]
      field_simp [T.wn] <;> ring
    · constructor
      · simp [shapeWeight,linWeight,h3]
        field_simp [T.yn] <;> ring
      · simp [shapeWeight,linWeight,h1]

theorem nonzero_weight_shape {x v y w : K} (T : FourTypes A B x v y w)
    {d : J} {s : Fin 4} (hn : shapeWeight A B x v y w s d ≠ 0) :
    Shape A B x v y w s d := by
  have hd : ActiveZero A B d := by
    by_contra hh
    exact hn (H.weight_inactive T hh s)
  rcases T.classify d hd with h|h|h|h
  · have hh := H.weights_of_A T h
    fin_cases s
    · simpa [Shape] using h
    · exact False.elim (hn hh.2.1)
    · exact False.elim (hn hh.2.2.1)
    · exact False.elim (hn hh.2.2.2)
  · have hh := H.weights_of_B T h
    fin_cases s
    · exact False.elim (hn hh.1)
    · simpa [Shape] using h
    · exact False.elim (hn hh.2.2.1)
    · exact False.elim (hn hh.2.2.2)
  · have hh := H.weights_of_C T h
    fin_cases s
    · exact False.elim (hn hh.1)
    · exact False.elim (hn hh.2.1)
    · simpa [Shape] using h
    · exact False.elim (hn hh.2.2.2)
  · have hh := H.weights_of_D T h
    fin_cases s
    · exact False.elim (hn hh.1)
    · exact False.elim (hn hh.2.1)
    · exact False.elim (hn hh.2.2.1)
    · simpa [Shape] using h

theorem exists_each_shape {x v y w : K} (T : FourTypes A B x v y w) (s : Fin 4) :
    ∃ d, Shape A B x v y w s d := by
  have hs := H.sum_shapeWeight x v y w s
  by_contra hn
  have hz : ∀ d : J, shapeWeight A B x v y w s d=0 := by
    intro d
    by_contra hd
    exact hn ⟨d,H.nonzero_weight_shape T hd⟩
  rw [Finset.sum_eq_zero (fun d _ => hz d)] at hs
  exact one_ne_zero hs.symm

end ZeroStart
end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.ZeroStart.exists_each_shape
