import SerialFour.CharThreeShearTranspose

open Matrix
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type*} [Field K] [Fintype J]

def cross (a b : Fin 3 → K) (i j : Fin 3) : K :=
  a i*b j-a j*b i

theorem cross_rev (a b : Fin 3 → K) (i j : Fin 3) :
    cross a b j i = -cross a b i j := by unfold cross; ring

theorem cross_triangle (a b : Fin 3 → K) (i j k : Fin 3) :
    a i*cross a b j k = a j*cross a b i k-a k*cross a b i j := by
  unfold cross
  ring

theorem cross_ne_of_cross_left (a b : Fin 3 → K) {i j k : Fin 3}
    (hij : cross a b i j≠0) (hik : cross a b i k=0) (hk : a k≠0) :
    cross a b j k≠0 := by
  intro hz
  have hh := cross_triangle a b i j k
  rw [hz,hik,mul_zero,mul_zero,zero_sub] at hh
  exact mul_ne_zero hk hij (neg_eq_zero.mp hh.symm)

theorem cross_ne_of_cross_right (a b : Fin 3 → K) {i j k : Fin 3}
    (hij : cross a b i j=0) (hik : cross a b i k≠0) (hj : a j≠0) :
    cross a b j k≠0 := by
  intro hz
  have hh := cross_triangle a b i j k
  rw [hz,hij,mul_zero,mul_zero,sub_zero] at hh
  exact mul_ne_zero hj hik hh.symm

theorem pivotA_cross (A : Matrix (Fin 3) J K) (i : Fin 3) (g d : J)
    (ha : A i g≠0) (u : Fin 2) :
    A i g*pivotA A i g u d =
      cross (fun r=>A r g) (fun r=>A r d) i (i.succAbove u) := by
  unfold pivotA cross
  field_simp [ha] <;> ring

theorem pivotB_cross (B : Matrix J (Fin 3) K) (i : Fin 3) (g d : J)
    (hb : B g i≠0) (u : Fin 2) :
    B g i*pivotB B i g d u =
      cross (fun r=>B g r) (fun r=>B d r) i (i.succAbove u) := by
  unfold pivotB cross
  field_simp [hb] <;> ring

theorem viable3_transpose (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hV : Viable3 A B) : Viable3 B.transpose A.transpose := by
  intro g hg
  obtain ⟨h,l,hh⟩ := hV g ⟨hg.2,hg.1⟩
  have heA : detA3 B.transpose g h l = detB3 B g h l := by
    rw [detA3_formula,detB3_formula]
    simp [Matrix.transpose_apply] <;> ring
  have heB : detB3 A.transpose g h l = detA3 A g h l := by
    rw [detB3_formula,detA3_formula]
    simp [Matrix.transpose_apply] <;> ring
  exact ⟨h,l,by rw [heA]; exact hh.2,by rw [heB]; exact hh.1⟩

/-- Viability suffices to exclude two active rows plus a one-sided
third entry, even though the aggregate need not be an identity. -/
theorem two_active_third_col_impossible (A : Matrix (Fin 3) J K)
    (B : Matrix J (Fin 3) K) (hNo : ¬Serial3 A B) (hV : Viable3 A B)
    {g : J} {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hia : A i g≠0) (hib : B g i≠0) (hja : A j g≠0) (hjb : B g j≠0)
    (hka : A k g≠0) : False := by
  obtain ⟨h,l,hC⟩ := hV g ⟨⟨i,hia⟩,⟨i,hib⟩⟩
  have hNi := no_pivot_serial2 hNo hia hib
  obtain ⟨x,y,hx,hy⟩ := offdiag_pair_of_noSerial2 hNi (compatible_pivot A B hia hib hC)
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hik.symm
  have hst : s≠t := fun h => hjk (hs.symm.trans ((congrArg i.succAbove h).trans ht))
  have hd : ∃ d, pivotA A i g s d≠0 ∧ pivotA A i g t d=0 ∧
      pivotB B i g d s=0 ∧ pivotB B i g d t≠0 := by
    fin_cases s <;> fin_cases t
    · exact False.elim (hst rfl)
    · exact ⟨x,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2⟩
    · exact ⟨y,hy.2.1,hy.1,hy.2.2.2,hy.2.2.1⟩
    · exact False.elim (hst rfl)
  obtain ⟨d,hd1,hd2,hd3,hd4⟩ := hd
  let a : Fin 3→K := fun r=>A r g
  let c : Fin 3→K := fun r=>A r d
  let b : Fin 3→K := fun r=>B g r
  let e : Fin 3→K := fun r=>B d r
  have hAij : cross a c i j≠0 := by
    rw [←hs,←pivotA_cross A i g d hia s]
    exact mul_ne_zero hia hd1
  have hAik : cross a c i k=0 := by
    rw [←ht,←pivotA_cross A i g d hia t,hd2,mul_zero]
  have hBij : cross b e i j=0 := by
    rw [←hs,←pivotB_cross B i g d hib s,hd3,mul_zero]
  have hBik : cross b e i k≠0 := by
    rw [←ht,←pivotB_cross B i g d hib t]
    exact mul_ne_zero hib hd4
  have hAji : cross a c j i≠0 := by rw [cross_rev]; exact neg_ne_zero.mpr hAij
  have hAjk := cross_ne_of_cross_left a c hAij hAik hka
  have hBjk := cross_ne_of_cross_right b e hBij hBik hjb
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hjk.symm
  have huv : u≠v := fun h=>hik (hu.symm.trans ((congrArg j.succAbove h).trans hv))
  have hP1 : pivotA A j g u d≠0 := by
    intro hz
    apply hAji
    rw [←hu,←pivotA_cross A j g d hja u,hz,mul_zero]
  have hP2 : pivotA A j g v d≠0 := by
    intro hz
    apply hAjk
    rw [←hv,←pivotA_cross A j g d hja v,hz,mul_zero]
  have hPB : pivotB B j g d v≠0 := by
    intro hz
    apply hBjk
    rw [←hv,←pivotB_cross B j g d hjb v,hz,mul_zero]
  have hPure := pure2_of_noSerial2 (no_pivot_serial2 hNo hja hjb)
    ⟨h,l,compatible_pivot A B hja hjb hC⟩
    (show IsBilateral (pivotA A j g) (pivotB B j g) d from ⟨⟨u,hP1⟩,⟨v,hPB⟩⟩)
  fin_cases u <;> fin_cases v
  · exact huv rfl
  · exact hPure.1.elim hP1 hP2
  · exact hPure.1.elim hP2 hP1
  · exact huv rfl

theorem two_active_third_impossible (A : Matrix (Fin 3) J K)
    (B : Matrix J (Fin 3) K) (hNo : ¬Serial3 A B) (hV : Viable3 A B)
    {g : J} {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hia : A i g≠0) (hib : B g i≠0) (hja : A j g≠0) (hjb : B g j≠0)
    (hk : A k g≠0 ∨ B g k≠0) : False := by
  rcases hk with ha|hb
  · exact two_active_third_col_impossible A B hNo hV hij hik hjk hia hib hja hjb ha
  · exact two_active_third_col_impossible B.transpose A.transpose
      (fun h=>hNo ((serial3_transpose_iff A B).mp h)) (viable3_transpose A B hV)
      hij hik hjk hib hia hjb hja hb

end
end SerialFour.CharThree

#print axioms SerialFour.CharThree.two_active_third_impossible
