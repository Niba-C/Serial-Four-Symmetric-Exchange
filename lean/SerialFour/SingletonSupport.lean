import SerialFour.SafeCharFour
import SerialFour.SingletonRules

open Matrix
open scoped BigOperators
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem sum4_order (v : Fin 4→K) {i j k l : Fin 4}
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    (∑ r,v r)=v i+v j+v k+v l := by
  obtain ⟨e,h0,h1,h2,h3⟩ := PairData.exists_perm_four i j k l ij ik il jk jl kl
  rw [←Equiv.sum_comp e v,Fin.sum_univ_four,h0,h1,h2,h3]

theorem beta_order (z b : Fin 4→K) (q : Fin 4) {i j k l : Fin 4}
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    beta z b q=b i*(z i-z q)+b j*(z j-z q)+b k*(z k-z q)+b l*(z l-z q) :=
  sum4_order _ ij ik il jk jl kl

theorem beta_pure (z b : Fin 4→K) (q l : Fin 4) (hp : ∀ r,r≠l→b r=0) :
    beta z b q=b l*(z l-z q) := by
  unfold beta
  rw [Finset.sum_eq_single l]
  · intro r _ ne; rw [hp r ne,zero_mul]
  · simp

theorem pure_vec (a : Fin 4→K) (j : Fin 4) (hp : ∀ r,r≠j→a r=0) :
    ∀ r,a r=a j*e j r := by
  intro r
  by_cases h : r=j
  · subst r
    simp [e]
  · simp [e,h,hp r h]

theorem two_vec (a : Fin 4→K) (j k : Fin 4) (jk : j≠k)
    (hp : ∀ r, r ≠ j → r ≠ k → a r = 0) :
    ∀ r,a r=a j*e j r+a k*e k r := by
  intro r
  by_cases rj : r=j
  · subst r
    simp [e,jk]
  · by_cases rk : r=k
    · subst r
      simp [e,jk.symm]
    · simp [e,rj,rk,hp r rj rk]

end
end SerialFour.FinalCert
