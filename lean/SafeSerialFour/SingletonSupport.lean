import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonRules

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalCert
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

theorem Chosen.beta_zero_at_supported_col [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    (j : Fin 4) (aj : A j d≠0) (diff : A j d-A (f j) d≠0) :
    beta z (B d) (f j)=0 := by
  by_contra nz
  exact ((C.mixed_iff j d inactive).mpr ⟨diff,nz⟩) (C.center_col_Tzero hMin j d aj)

theorem Chosen.no_target_at_row_if_missing_other [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    {j k i : Fin 4} (ji : j≠i) (aj : A j d≠0) (bk : B d k≠0)
    (bi : B d i=0) (bt : beta z (B d) j≠0) :
    f k≠j := by
  intro eq
  have ak := (mul_eq_zero.mp (inactive k)).resolve_right bk
  have diff : A k d-A (f k) d≠0 := by rw [ak,eq,zero_sub]; exact neg_ne_zero.mpr aj
  have bn : beta z (B d) (f k)≠0 := eq.symm ▸ bt
  have mixed := (C.mixed_iff k d inactive).mpr ⟨diff,bn⟩
  have H := C.center_row_Tsupport hMin k d mixed bk
  exact H.dRest i (by rw [eq]; exact ji.symm) bi

/-- If a nonzero pair is centered at i and its partner row vanishes there,
both partner factors vanish there except that the column at f(i) is nonzero. -/
theorem Chosen.partner_basic [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i : Fin 4) (d : J)
    (inactive : ∀ t,A t d*B d t=0)
    (mixed : pairTerm (B*A) (n i) d≠0) :
    A i d=0 ∧ A (f i) d≠0 ∧ B d (f i)=0 ∧ beta z (B d) (f i)≠0 := by
  have ai : A i d=0 := by
    by_contra nz
    exact mixed (C.center_col_Tzero hMin i d nz)
  obtain ⟨diff,bt⟩ := (C.mixed_iff i d inactive).mp mixed
  have aj : A (f i) d≠0 := by
    rw [ai,zero_sub,neg_ne_zero] at diff
    exact diff
  exact ⟨ai,aj,(mul_eq_zero.mp (inactive (f i))).resolve_left aj,bt⟩

end
end SafeSerialFour.FinalCert
