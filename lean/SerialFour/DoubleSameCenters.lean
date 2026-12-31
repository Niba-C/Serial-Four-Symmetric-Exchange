import SerialFour.CharThreeDoubleSameCommon

open Matrix
open scoped BigOperators
namespace SerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem choose_dup (P : NormalizedPlane A B) (hM : MinimumFailure A B)
    {t : K} (ht : t≠0) (ht1 : t≠1) (hz : ∀k,P.z k=zc t k)
    {g h : J} (E : AtTwo A B t g 0) (F : AtTwo A B t h 1) :
    ∃n,Nonempty (AtDup A B t n 3) := by
  obtain ⟨n,hn⟩:=centered_exists A B hM.1 P.n1 3
  obtain ⟨i,j,c,hi,hij,hc,ha⟩:=P.column_shape n (hn.active A B)
  have hi3 : i=3 := (hi.2 3 hn.1).symm
  subst i
  have hsum:=P.row_sum n (hn.active A B)
  rw [Fin.sum_univ_four] at hsum
  have hsum' : sumRow B n=0:=hsum
  fin_cases j
  · exact ⟨n,⟨⟨c,hc,hn,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩⟩
  · exact ⟨n,⟨⟨c,hc,hn,fun k=>by rw [ha,hz,hz]; simp [zc],hsum'⟩⟩⟩
  · obtain ⟨G⟩:=atTwo_of_column P ht1 hz hn (by decide) hc ha
    obtain ⟨m,⟨H⟩⟩ := choose_three P hM ht ht1 hz E F
    exact False.elim (no_three_same_charThree P hM ht ht1 hz E F G H (E.exists_partner hM))
  · exact False.elim (hij rfl)

end
end SerialFour.FinalRanks.DoubleSame

#print axioms SerialFour.FinalRanks.DoubleSame.choose_three
#print axioms SerialFour.FinalRanks.DoubleSame.choose_dup
