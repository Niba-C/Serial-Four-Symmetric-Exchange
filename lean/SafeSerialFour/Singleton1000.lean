import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonTypeLists

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem rep_mixed_value {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (z : Fin 4→K) (f : Fin 4→Fin 4) (i : Fin 4) (g d : J) (a b : K)
    (ae : ∀t,A t g=a*(z t-z (f i)))
    (be : ∀t,B g t=b*(e i t-e (f i) t))
    (inactive : ∀t,A t d*B d t=0) :
    pairTerm (B*A) g d= -(a*b)*(A i d-A (f i) d)*beta z (B d) (f i) := by
  have ng : (B*A) g d=b*(A i d-A (f i) d) := by
    rw [Matrix.mul_apply]
    simp_rw [be,mul_assoc,sub_mul]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,sum_e_mul,sum_e_mul]
  have dn : (B*A) d g=a*beta z (B d) (f i) := by
    rw [Matrix.mul_apply,beta,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ae k]
    ring
  have dd : (B*A) d d=0 := by
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro t
    simpa [mul_comm] using inactive t
  unfold pairTerm
  rw [ng,dn,dd]
  ring

theorem rep_trace_value {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    (z : Fin 4→K) (f : Fin 4→Fin 4) (i : Fin 4) (g : J) (a b : K)
    (ae : ∀t,A t g=a*(z t-z (f i)))
    (be : ∀t,B g t=b*(e i t-e (f i) t)) :
    (B*A) g g=(a*b)*(z i-z (f i)) := by
  rw [Matrix.mul_apply]
  simp_rw [be,ae]
  calc
    _ = (a*b)*(∑ t : Fin 4, (e i t*(z t-z (f i))-e (f i) t*(z t-z (f i)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,sum_e_mul,sum_e_mul,sub_self,sub_zero]

theorem Chosen.partner_inactive [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) (i : Fin 4) (d : J)
    (mixed : pairTerm (B*A) (n i) d≠0) : ∀ t,A t d*B d t=0 := by
  intro k
  by_contra act
  exact mixed (senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin)
    ⟨i,(mul_ne_zero_iff.mp (C.active_at i)).1,(mul_ne_zero_iff.mp (C.active_at i)).2⟩
    ⟨k,(mul_ne_zero_iff.mp act).1,(mul_ne_zero_iff.mp act).2⟩)

theorem same_target_pure_pool_impossible [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (hMin : MinimumFailure A B) {i k : Fin 4}
    (ik : i≠k) (same : f i=f k)
    (pi : ∀d,pairTerm (B*A) (n i) d≠0→∀t,t≠f i→A t d=0)
    (pk : ∀d,pairTerm (B*A) (n k) d≠0→∀t,t≠f k→A t d=0) : False := by
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  obtain ⟨c,d,cn,dn,ce,de⟩ := C.rep k
  have hae (t : Fin 4) : A t (n i)=a*(z t-z (f i)) := ae t
  have hbe (t : Fin 4) : B (n i) t=b*(e i t-e (f i) t) := be t
  have hce (t : Fin 4) : A t (n k)=c*(z t-z (f k)) := ce t
  have hde (t : Fin 4) : B (n k) t=d*(e k t-e (f k) t) := de t
  have pt (u : J) : (c*d)*pairTerm (B*A) (n i) u=(a*b)*pairTerm (B*A) (n k) u := by
    by_cases mixi : pairTerm (B*A) (n i) u=0
    · by_cases mixk : pairTerm (B*A) (n k) u=0
      · rw [mixi,mixk,mul_zero,mul_zero]
      · have ina := C.partner_inactive hMin k u mixk
        have ai := pk u mixk i (by rw [←same]; exact (C.fl i).symm)
        have ak := pk u mixk k (C.fl k).symm
        rw [rep_mixed_value z f i (n i) u a b hae hbe ina,
            rep_mixed_value z f k (n k) u c d hce hde ina,ai,ak,same]
        ring
    · have ina := C.partner_inactive hMin i u mixi
      have ai := pi u mixi i (C.fl i).symm
      have ak := pi u mixi k (by rw [same]; exact (C.fl k).symm)
      rw [rep_mixed_value z f i (n i) u a b hae hbe ina,
          rep_mixed_value z f k (n k) u c d hce hde ina,ai,ak,same]
      ring
  have eq : (c*d)*(∑u : J,pairTerm (B*A) (n i) u)=(a*b)*(∑u : J,pairTerm (B*A) (n k) u) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _=>pt u)
  rw [gram_pairTerm_sum A B hMin.1,gram_pairTerm_sum A B hMin.1,
      rep_trace_value z f i (n i) a b hae hbe,rep_trace_value z f k (n k) c d hce hde] at eq
  have nz : (3:K)*(a*b)*(c*d)*(z i-z k)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero SafeCharFour.three_ne (mul_ne_zero an bn))
      (mul_ne_zero cn dn)) (sub_ne_zero.mpr (fun h=>ik (C.zd h)))
  apply nz
  rw [same] at eq
  linear_combination eq

theorem C_rep_pure {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {i v w t : Fin 4} {d : J}
    (H : HasRep A B d (Ctype z f i v w)) (ne : t≠f i) : A t d=0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := H
  rw [ae t]
  simp [Ctype,e,ne]

theorem singleton1000_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1000 n) : False := by
  apply same_target_pure_pool_impossible C hMin (i:=1) (k:=2) (by decide) (by decide)
  · intro d mix t ne
    have T := C.partner_types hMin 1 2 3 d (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.partner_inactive hMin 1 d mix) mix
    rcases (types1000_1 A B x y d).mp T with H|H
    · exact C_rep_pure H ne
    · exact C_rep_pure H ne
  · intro d mix t ne
    have T := C.partner_types hMin 2 1 3 d (by decide) (by decide) (by decide) (by decide) (by decide)
      (C.partner_inactive hMin 2 d mix) mix
    exact C_rep_pure ((types1000_2 A B x y d).mp T) ne

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.same_target_pure_pool_impossible
#print axioms SafeSerialFour.FinalCert.singleton1000_impossible
