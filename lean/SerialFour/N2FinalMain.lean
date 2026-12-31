import SerialFour.CharThreeTranspose

open Matrix
open scoped BigOperators
namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

namespace FinalRanks
def Centered (d : J) (i : Fin 4) : Prop :=
  A i d*B d i≠0 ∧ ∀ j,A j d*B d j≠0→j=i

def N1Frame : Prop := ∀ d,IsActive A B d→∃ i,Centered A B d i

theorem minimum_N1_of_no_O (hNoO : ∀ d,IsActive A B d→(B*A) d d≠0)
    (hSingleton : ∀ d,(B*A) d d≠0→∃ i : Fin 4,A i d*B d i≠0 ∧
      ∀ j,A j d*B d j≠0→j=i) : N1Frame A B :=
  fun d hd => hSingleton d (hNoO d hd)

theorem centered_exists (hAB : A*B=1) (hN1 : N1Frame A B) (i : Fin 4) :
    ∃ d,Centered A B d i := by
  have hExists : ∃ d,A i d*B d i≠0 := by
    by_contra! hn
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M i i) hAB
    change (∑ d : J,A i d*B d i)=(1 : Matrix (Fin 4) (Fin 4) K) i i at he
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at he
    exact (zero_ne_one : (0:K) ≠ 1) (by simpa [Matrix.one_apply] using he)
  obtain ⟨d,hd⟩ := hExists
  obtain ⟨j,hj⟩ := hN1 d ⟨i,(mul_ne_zero_iff.mp hd).1,(mul_ne_zero_iff.mp hd).2⟩
  exact ⟨d,(hj.2 i hd).symm ▸ hj⟩

theorem centered_trace {d : J} {i : Fin 4} (h : Centered A B d i) :
    (B*A) d d=A i d*B d i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    by_contra hn
    exact hj (h.2 j (by rwa [mul_comm] at hn))
  · simp

theorem centered_trace_ne {d : J} {i : Fin 4} (h : Centered A B d i) :
    (B*A) d d≠0 := by rw [centered_trace A B h]; exact h.1

end FinalRanks
#print axioms FinalRanks.minimum_N1_of_no_O
end SerialFour
