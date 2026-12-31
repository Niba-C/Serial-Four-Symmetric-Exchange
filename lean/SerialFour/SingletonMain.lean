import SerialFour.SingletonPlane

open scoped BigOperators Matrix
open SerialFour.FinalRanks
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def replaceF (f : Fin 4→Fin 4) (i j : Fin 4) : Fin 4→Fin 4 := fun r=>if r=i then j else f r
def replaceN (n : Fin 4→J) (i : Fin 4) (d : J) : Fin 4→J := fun r=>if r=i then d else n r

theorem Chosen.replace {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J} (C : Chosen A B z f n)
    (i j : Fin 4) (ij : i≠j) (d : J) (H : HasRep A B d (Arrow z i j)) :
    Chosen A B z (replaceF f i j) (replaceN n i d) := by
  refine ⟨C.zd,?_,?_⟩
  · intro r
    by_cases ri : r=i
    · subst r; simpa [replaceF] using ij.symm
    · simpa [replaceF,ri] using C.fl r
  · intro r
    by_cases ri : r=i
    · subst r; simpa [replaceF,replaceN,Arrow,N] using H
    · simpa [replaceF,replaceN,Arrow,N,ri] using C.rep r

def crossPair (i j : Fin 4) : Prop :=
  (i=0∨i=1) ↔ ¬(j=0∨j=1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_relabel_1002 :
    ∀ i j : Fin 4,crossPair i j→∃ p : Equiv.Perm (Fin 4),
      relabelF (replaceF f1032 i j) p=f1002 := by
  unfold crossPair
  decide

theorem crossing_of_pair_mix {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {d : J} {i j : Fin 4} (H : HasRep A B d (Arrow z i j))
    (mix : B d 0+B d 1≠0) : crossPair i j := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [be 0,be 1] at mix
  fin_cases i <;> fin_cases j
  all_goals norm_num [crossPair] at ⊢
  all_goals norm_num [Arrow,N,e] at mix
  all_goals ring_nf at mix

end
end SerialFour.FinalCert
