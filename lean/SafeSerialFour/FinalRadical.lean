import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalPlaneBasis

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- A basis with its first vector in the radical of the entire active
row pairing. All active columns avoid that radical. -/
structure RadicalPlane where
  P : PlaneBasis (colSpace A B)
  u_ne : P.u≠0
  row_annihilates : ∀ d,IsActive A B d→(∑ i : Fin 4,B d i*P.u i)=0
  col_not_radical : ∀ d,IsActive A B d→¬∃ a : K,∀ i,A i d=a*P.u i
  rankA : Module.finrank K (colSpace A B)=2
  rankB : Module.finrank K (rowSpace A B)=3

theorem exists_radical_plane [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B)
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0)
    (hRankA : Module.finrank K (colSpace A B)=2)
    (hRankB : Module.finrank K (rowSpace A B)=3) :
    Nonempty (RadicalPlane A B) := by
  obtain ⟨g,h,hg,hh,P,hP0,hP1⟩ := exists_col_basis A B hMin hN1 hRankA
  have hgN := hN1.noO A B g hg
  have hhN := hN1.noO A B h hh
  have hNN := minimum_trace_pair_zero A B hMin
  let w : Vec := fun i=>(B*A) g h*A i g-(B*A) g g*A i h
  let z : Vec := fun i=>A i g
  have hwMem : w∈colSpace A B := by
    change (B*A) g h • (fun i=>A i g)-(B*A) g g • (fun i=>A i h)∈colSpace A B
    exact (colSpace A B).sub_mem ((colSpace A B).smul_mem _ (col_mem A B hg))
      ((colSpace A B).smul_mem _ (col_mem A B hh))
  have hzMem := col_mem A B hg
  have hMinor : w P.r*z P.s-w P.s*z P.r≠0 := by
    intro he
    apply mul_ne_zero hgN P.minor
    rw [hP0,hP1]
    dsimp [w,z] at he
    linear_combination he
  have hwNe : w≠0 := by intro he; exact hMinor (by rw [he]; simp)
  have hSpan := rank_two_vec_span (colSpace A B) hRankA hwMem hzMem P.r P.s hMinor
  have hCoord (i : Fin 4) : w i≠0∨z i≠0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 i
    obtain ⟨a,b,hs⟩ := hSpan (fun k=>A k d) (col_mem A B (hd.active A B))
    have hd0 : A i d=a*w i+b*z i := hs i
    exact (mul_ne_zero_iff.mp hd.1).1 (by rw [hd0,hn.1,hn.2]; ring)
  have hAnn (d : J) (hd : IsActive A B d) : ∑ i : Fin 4,B d i*w i=0 := by
    have hdN := hN1.noO A B d hd
    have he := traced_rectangle (B*A) g d h hgN hdN hhN
      (hNN g d hgN hdN) (hNN g h hgN hhN) (hNN d h hdN hhN) (hTriple g d h hg hd hh)
    calc
      _ = (B*A) g h*(B*A) d g-(B*A) g g*(B*A) d h := by
        simp only [w,Matrix.mul_apply]
        simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by linear_combination -he
  have hNot (d : J) (hd : IsActive A B d) : ¬∃ a : K,∀ i,A i d=a*w i := by
    rintro ⟨a,ha⟩
    apply hN1.noO A B d hd
    rw [Matrix.mul_apply]
    simp_rw [ha,mul_left_comm (B d _) a,←Finset.mul_sum,hAnn d hd,mul_zero]
  exact ⟨⟨⟨w,z,hwMem,hzMem,P.r,P.s,hMinor,hSpan,hCoord⟩,hwNe,hAnn,hNot,hRankA,hRankB⟩⟩

/-- Public normalized rank-(2,3) model used by the finite final rank
branches. The coordinate classes are level sets of z, every active
column vanishes on exactly one level class and every active row sums
to zero. No multiplicity or positivity assumption is present. -/
structure NormalizedPlane where
  z : Vec (K:=K)
  rankA : Module.finrank K (colSpace A B)=2
  rankB : Module.finrank K (rowSpace A B)=3
  n1 : N1Frame A B
  z_nonconstant : ∃ i j,z i≠z j
  no_three : ∀ i j k : Fin 4,i≠j→i≠k→j≠k→z i=z j→z i=z k→False
  column_shape : ∀ d,IsActive A B d→∃ i j : Fin 4,∃ c : K,
    Centered A B d i ∧ z i≠z j ∧ c≠0 ∧ ∀ k,A k d=c*(z k-z j)
  row_sum : ∀ d,IsActive A B d→(∑ k : Fin 4,B d k)=0

namespace NormalizedPlane
variable (P : NormalizedPlane A B)

theorem row_support {d : J} {i j : Fin 4} {c : K}
    (h : Centered A B d i) (hc : c≠0) (hs : ∀ k,A k d=c*(P.z k-P.z j)) :
    ∀ k,k≠i→P.z k≠P.z j→B d k=0 := by
  intro k hki hkj
  by_contra hn
  have ha : A k d≠0 := by rw [hs]; exact mul_ne_zero hc (sub_ne_zero.mpr hkj)
  exact hki (h.2 k (mul_ne_zero ha hn))

def affine_z (a b : K) (hb : b≠0) : NormalizedPlane A B := by
  refine ⟨fun i=>a+b*P.z i,P.rankA,P.rankB,P.n1,?_,?_,?_,P.row_sum⟩
  · obtain ⟨i,j,hij⟩ := P.z_nonconstant
    exact ⟨i,j,fun he=>hij (mul_left_cancel₀ hb (add_left_cancel he))⟩
  · intro i j k hij hik hjk h1 h2
    exact P.no_three i j k hij hik hjk (mul_left_cancel₀ hb (add_left_cancel h1))
      (mul_left_cancel₀ hb (add_left_cancel h2))
  · intro d hd
    obtain ⟨i,j,c,hi,hij,hc,hs⟩ := P.column_shape d hd
    refine ⟨i,j,c/b,hi,fun he=>hij (mul_left_cancel₀ hb (add_left_cancel he)),div_ne_zero hc hb,?_⟩
    intro k
    rw [hs]
    field_simp [hb]
    ring

@[simp] theorem affine_z_z (a b : K) (hb : b≠0) (i : Fin 4) :
    (P.affine_z A B a b hb).z i=a+b*P.z i := rfl

end NormalizedPlane

#print axioms exists_radical_plane
#print axioms NormalizedPlane.affine_z
end
end SafeSerialFour.FinalRanks
