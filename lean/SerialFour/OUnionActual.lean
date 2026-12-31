import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.OUnionLinear

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem two_active_remaining {p : Fin 4→Prop} {a b c : Fin 4} (hab : a≠b)
    (hac : a≠c) (hbc : b≠c) (ha : p a) (hb : p b) (hc : p c) (i : Fin 4) :
    ∃ r s : Fin 3,r≠s ∧ p (i.succAbove r) ∧ p (i.succAbove s) := by
  have hh : ∃ x y : Fin 4,x≠y ∧ x≠i ∧ y≠i ∧ p x ∧ p y := by
    by_cases hai : a=i
    · exact ⟨b,c,hbc,fun h=>hab (hai.trans h.symm),fun h=>hac (hai.trans h.symm),hb,hc⟩
    · by_cases hbi : b=i
      · exact ⟨a,c,hac,hai,fun h=>hbc (hbi.trans h.symm),ha,hc⟩
      · exact ⟨a,b,hab,hai,hbi,ha,hb⟩
  obtain ⟨x,y,hxy,hxi,hyi,hx,hy⟩ := hh
  obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq hxi
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hyi
  exact ⟨r,s,fun h=>hxy (hr.symm.trans ((congrArg i.succAbove h).trans hs)),hr.symm ▸ hx,hs.symm ▸ hy⟩

/-- Three activities and no row where both factors vanish make every
complementary triple containing that donor dense-local. -/
theorem inverse_inactive_of_three_union [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hNo : ¬SerialFlag A B)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    {g : Fin 4} {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : A a (f g)*B (f g) a≠0) (hb : A b (f g)*B (f g) b≠0)
    (hc : A c (f g)*B (f g) c≠0)
    (hUnion : ∀ i,A i (f g)≠0∨B (f g) i≠0) :
    ∀ j≠g,∀ i,(A.submatrix id f)⁻¹ j i*(B.submatrix f id)⁻¹ i j=0 := by
  intro j hj i
  obtain ⟨d,hd⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
  obtain ⟨r,s,hrs,hr,hs⟩ := two_active_remaining
    (p:=fun k=>A k (f g)*B (f g) k≠0) hab hac hbc ha hb hc i
  obtain ⟨t,hrt,hst⟩ := exists_third3 r s hrs
  apply inverse_inactive_of_dense_local A B hNo f hA hB i j d
  right
  refine ⟨r,s,t,hrs,hrt,hst,?_,?_,?_⟩
  · simpa [hd] using hr
  · simpa [hd] using hs
  · simpa [hd] using hUnion (i.succAbove t)

/-- Literal O donor case with at least three active rows and full union of
column/row supports, in an actual minimum counterexample. -/
theorem minimum_O_three_union_impossible [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (g : J) (ht : (B*A) g g=0)
    {a b c : Fin 4} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : A a g*B g a≠0) (hb : A b g*B g b≠0) (hc : A c g*B g c≠0)
    (hUnion : ∀ i,A i g≠0∨B g i≠0) : False := by
  obtain ⟨f,hA,hB,⟨d,hd⟩⟩ := minimum_bilateral_usable A B hMin g
  let X := A.submatrix id f
  let Y := B.submatrix f id
  have hYX : Y*X=(B*A).submatrix f f := rfl
  have hdiag : (Y*X) d d=0 := by rw [hYX]; simpa [Matrix.submatrix_apply,hd] using ht
  have hp i : (Y*X) d i*(Y*X) i d=0 := by
    have hh := minimum_zero_trace_active_all_pair_zero A B hMin g ht ⟨a,ha⟩ (f i)
    unfold pairTerm at hh
    rw [ht,zero_mul,zero_sub] at hh
    rw [hYX]
    simpa [Matrix.submatrix_apply,hd] using neg_eq_zero.mp hh
  have hi := inverse_inactive_of_three_union A B (minimum_noFlag A B hMin) f hA hB
    hab hac hbc (g:=d) (by simpa [hd] using ha) (by simpa [hd] using hb)
    (by simpa [hd] using hc) (by simpa [hd] using hUnion)
  exact dense_union_O_impossible X Y hA hB d hdiag hp hi
    (by simpa [X,Y,hd] using hUnion) hab hac hbc
    (by simpa [X,Y,hd] using ha) (by simpa [X,Y,hd] using hb)
    (by simpa [X,Y,hd] using hc)

end
end SerialFour

#print axioms SerialFour.inverse_inactive_of_three_union
#print axioms SerialFour.minimum_O_three_union_impossible
