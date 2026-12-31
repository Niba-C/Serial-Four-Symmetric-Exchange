import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonCycleArrows

open scoped BigOperators Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem beta_as_dot (z b : Fin 4→K) (i : Fin 4) :
    beta z b i=(∑r,b r*z r)-(∑r,b r)*z i := by
  unfold beta
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_mul]

theorem cycle_constant_except (a : Fin 4→K) (p : Fin 4)
    (h : ∀i,i≠p→a i=a (f1230 i)) : ∀ i,a i=a 0 := by
  have h0 : (0:Fin 4)≠p→a 0=a 1 := h 0
  have h1 : (1:Fin 4)≠p→a 1=a 2 := h 1
  have h2 : (2:Fin 4)≠p→a 2=a 3 := h 2
  have h3 : (3:Fin 4)≠p→a 3=a 0 := h 3
  intro i
  fin_cases p <;> fin_cases i <;> simp_all

def Neutral (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (n : Fin 4→J) (d : J) : Prop :=
  ∀ i,pairTerm (B*A) (n i) d=0

theorem Chosen.neutral_annihilates [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (d : J)
    (ina : ∀i,A i d*B d i=0) (neu : Neutral A B n d) :
    (∑i,B d i)=0 ∧ (∑i,B d i*z i)=0 := by
  have eq_of_nz (i : Fin 4) (h : beta z (B d) (f1230 i)≠0) : A i d=A (f1230 i) d := by
    by_contra hn
    exact ((C.mixed_iff i d ina).mpr ⟨sub_ne_zero.mpr hn,h⟩) (neu i)
  have not_const (h : ∀i,A i d=A 0 d) : False := by
    obtain ⟨i,ai⟩ := (minimum_bilateral A B hMin).1 d
    obtain ⟨j,bj⟩ := (minimum_bilateral A B hMin).2 d
    apply mul_ne_zero ai bj
    rw [h i,←h j]
    exact ina j
  have sum0 : (∑i,B d i)=0 := by
    by_contra nz
    by_cases all : ∀i,beta z (B d) (f1230 i)≠0
    · exact not_const (cycle_constant_except (fun i=>A i d) 0 (fun i _=>eq_of_nz i (all i)))
    · push_neg at all
      obtain ⟨p,hp⟩ := all
      have other (i : Fin 4) (ip : i≠p) : beta z (B d) (f1230 i)≠0 := by
        intro hi
        rw [beta_as_dot] at hi hp
        have hh : z (f1230 i)=z (f1230 p) := by
          apply mul_left_cancel₀ nz
          linear_combination hp-hi
        have inj : Function.Injective f1230 := by decide
        exact ip (inj (C.zd hh))
      exact not_const (cycle_constant_except (fun i=>A i d) p (fun i ip=>eq_of_nz i (other i ip)))
  refine ⟨sum0,?_⟩
  by_contra nz
  apply not_const
  exact cycle_constant_except (fun i=>A i d) 0 (fun i _=>eq_of_nz i (by
    rw [beta_as_dot,sum0,zero_mul,sub_zero]; exact nz))

theorem neutral_two_zeros {b z : Fin 4→K} (zd : Function.Injective z)
    (s0 : (∑i,b i)=0) (s1 : (∑i,b i*z i)=0)
    {i j : Fin 4} (ij : i≠j) (bi : b i=0) (bj : b j=0) :
    ∀ t,b t=0 := by
  obtain ⟨k,ki,kj⟩ := (show ∀i j:Fin 4,∃k,k≠i∧k≠j by decide) i j
  obtain ⟨l,il,jl,kl⟩ := PairData.exists_fourth i j k ij ki.symm kj.symm
  rw [sum4_order b ij ki.symm il kj.symm jl kl,bi,bj,zero_add,zero_add] at s0
  rw [sum4_order (fun i=>b i*z i) ij ki.symm il kj.symm jl kl,bi,bj,zero_mul,zero_mul,zero_add,zero_add] at s1
  have bk : b k=0 := by
    by_contra nz
    apply mul_ne_zero nz (sub_ne_zero.mpr (fun h=>kl (zd h)))
    linear_combination s1-z l*s0
  have bl : b l=0 := by simpa [bk] using s0
  intro t
  rcases four_exhaust (r:=i) (s:=j) (i:=k) (j:=l) ij ki kj il.symm jl.symm kl t with h|h|h|h
  · exact h.symm ▸ bi
  · exact h.symm ▸ bj
  · exact h.symm ▸ bk
  · exact h.symm ▸ bl

theorem Chosen.neutral_pure_zero [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {z : Fin 4→K} {n : Fin 4→J}
    (C : Chosen A B z f1230 n) (hMin : MinimumFailure A B) (d : J)
    (ina : ∀i,A i d*B d i=0) (neu : Neutral A B n d) (a0 : A 0 d≠0) :
    (∀t,t≠0→A t d=0)∧(∀t,t≠0→B d t≠0) := by
  have b0 := (mul_eq_zero.mp (ina 0)).resolve_left a0
  obtain ⟨s0,s1⟩ := C.neutral_annihilates hMin d ina neu
  have bn (t : Fin 4) (t0 : t≠0) : B d t≠0 := by
    intro bt
    have all := neutral_two_zeros C.zd s0 s1 t0 bt b0
    obtain ⟨r,hr⟩ := (minimum_bilateral A B hMin).2 d
    exact hr (all r)
  exact ⟨fun t h=>(mul_eq_zero.mp (ina t)).resolve_right (bn t h),bn⟩

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.Chosen.neutral_annihilates
#print axioms SafeSerialFour.FinalCert.Chosen.neutral_pure_zero
