import SerialFour.SafeCharFour
import SerialFour.SingletonRep
import SerialFour.FinalPartnerCancel

open scoped BigOperators Matrix
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Chosen actual centered singleton-class donors. The four-vector
coordinates are fixed; all scalar factors are genuine nonzero scales. -/
structure Chosen (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (z : Fin 4→K) (f : Fin 4→Fin 4) (n : Fin 4→J) : Prop where
  zd : Function.Injective z
  fl : ∀ i,f i≠i
  rep : ∀ i,HasRep A B (n i) (N z f i)

def beta (z b : Fin 4→K) (j : Fin 4) : K := ∑ r,b r*(z r-z j)

theorem sum_e_mul (v : Fin 4→K) (i : Fin 4) :
    (∑ r,e i r*v r)=v i := by
  classical
  simp [e,ite_mul]

theorem Chosen.A_zero {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (i k : Fin 4) :
    A k (n i)=0 ↔ k=f i := by
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  rw [ae k]
  change a*(z k-z (f i))=0 ↔ _
  exact ⟨fun h=>C.zd (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left an)),
    fun h=>by rw [h,sub_self,mul_zero]⟩

theorem Chosen.B_zero_away {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (i k : Fin 4) (ki : k≠i) (kj : k≠f i) :
    B (n i) k=0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  rw [be k]
  simp [N,e,ki,kj]

theorem Chosen.active_at {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (i : Fin 4) : A i (n i)*B (n i) i≠0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  refine mul_ne_zero (fun h=>(C.fl i) ((C.A_zero i i).mp h).symm) ?_
  rw [be i]
  simpa [N,e,Ne.symm (C.fl i)] using bn

theorem Chosen.n_trace_nonzero {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (i : Fin 4) : (B*A) (n i) (n i)≠0 := by
  have zero (k : Fin 4) (ki : k≠i) : B (n i) k*A k (n i)=0 := by
    by_cases kj : k=f i
    · rw [(C.A_zero i k).mpr kj,mul_zero]
    · rw [C.B_zero_away i k ki kj,zero_mul]
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · exact mul_ne_zero (mul_ne_zero_iff.mp (C.active_at i)).2 (mul_ne_zero_iff.mp (C.active_at i)).1
  · intro b _ ne; exact zero b ne
  · simp

theorem Chosen.mixed_iff {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B z f n) (i : Fin 4) (d : J)
    (inactive : ∀ k,A k d*B d k=0) :
    pairTerm (B*A) (n i) d≠0 ↔
      A i d-A (f i) d≠0 ∧ beta z (B d) (f i)≠0 := by
  obtain ⟨a,b,an,bn,ae,be⟩ := C.rep i
  have ng : (B*A) (n i) d=b*(A i d-A (f i) d) := by
    rw [Matrix.mul_apply]
    simp_rw [be]
    change (∑ r,b*(e i r-e (f i) r)*A r d)=_
    simp_rw [mul_assoc,sub_mul]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,sum_e_mul,sum_e_mul]
  have dn : (B*A) d (n i)=a*beta z (B d) (f i) := by
    rw [Matrix.mul_apply,beta,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ae k]
    change B d k*(a*(z k-z (f i)))=a*(B d k*(z k-z (f i)))
    ring
  have dd : (B*A) d d=0 := by
    rw [Matrix.mul_apply]
    apply Fintype.sum_eq_zero
    intro r
    simpa [mul_comm] using inactive r
  unfold pairTerm
  rw [ng,dn,dd,mul_zero,zero_sub,neg_ne_zero]
  simp [mul_ne_zero_iff,an,bn]

end
end SerialFour.FinalCert
