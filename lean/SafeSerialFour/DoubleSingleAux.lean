import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalNormalize
import SafeSerialFour.DoubleSameMain

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]

namespace NormalizedPlane
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (P : NormalizedPlane A B)

/-- Relabel the normalized coordinate plane by an actual permutation
of its four target coordinates. The radical remains all ones. -/
def rowPerm (e : Equiv.Perm (Fin 4)) :
    NormalizedPlane (chartA A e (fun _=>1)) (chartB B e (fun _=>1)) := by
  have hw : ∀i : Fin 4,(fun _ : Fin 4=>(1:K)) i≠0 := fun i=>one_ne_zero
  obtain ⟨ha,hb⟩:=chart_ranks A B e _ hw
  refine ⟨fun i=>P.z (e i),ha.trans P.rankA,hb.trans P.rankB,
    chart_N1 A B e _ hw P.n1,?_,?_,?_,?_⟩
  · obtain ⟨i,j,hij⟩:=P.z_nonconstant
    exact ⟨e.symm i,e.symm j,by simpa using hij⟩
  · intro i j k hij hik hjk h1 h2
    exact P.no_three (e i) (e j) (e k) (e.injective.ne hij)
      (e.injective.ne hik) (e.injective.ne hjk) h1 h2
  · intro d hd
    obtain ⟨i,j,c,hi,hij,hc,hshape⟩:=P.column_shape d
      ((chart_active_iff A B e _ hw d).mp hd)
    refine ⟨e.symm i,e.symm j,c,(chart_centered_iff A B e _ hw d (e.symm i)).mpr
      (by simpa using hi),by simpa using hij,hc,?_⟩
    intro k
    simp [hshape]
  · intro d hd
    have he:=P.row_sum d ((chart_active_iff A B e _ hw d).mp hd)
    calc
      _ = ∑ i : Fin 4,B d (e i) := by
        apply Finset.sum_congr rfl
        intro k _
        simp
      _ = _ := (Equiv.sum_comp e (fun i=>B d i)).trans he

@[simp] theorem rowPerm_z (e : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (P.rowPerm e).z i=P.z (e i) := rfl

/-- The two singleton coordinates may be exchanged, then the affine
z variable rescaled so that the first singleton again has value 1. -/
def swap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
@[simp] theorem swap23_0 : swap23 0=0 := by decide
@[simp] theorem swap23_1 : swap23 1=1 := by decide
@[simp] theorem swap23_2 : swap23 2=3 := by decide
@[simp] theorem swap23_3 : swap23 3=2 := by decide

def swapA (A : Matrix (Fin 4) J K) := chartA A swap23 (fun _=>1)
def swapB (B : Matrix J (Fin 4) K) := chartB B swap23 (fun _=>1)
def swapped (t : K) (ht : t≠0) : NormalizedPlane (swapA A) (swapB B) :=
  (P.rowPerm swap23).affine_z (swapA A) (swapB B) 0 t⁻¹ (inv_ne_zero ht)

@[simp] theorem swapped_z (t : K) (ht : t≠0) (i : Fin 4) :
    (P.swapped t ht).z i=t⁻¹*P.z (swap23 i) := by
  change 0+t⁻¹*P.z (swap23 i)=t⁻¹*P.z (swap23 i)
  exact zero_add _

theorem swapped_vals {t : K} (ht : t≠0)
    (h0 : P.z 0=0) (h1 : P.z 1=0) (h2 : P.z 2=1) (h3 : P.z 3=t) :
    (P.swapped t ht).z 0=0 ∧ (P.swapped t ht).z 1=0 ∧
      (P.swapped t ht).z 2=1 ∧ (P.swapped t ht).z 3=t⁻¹ := by
  simp [h0,h1,h2,h3,ht]

include P in theorem swapped_center {d : J} {i : Fin 4} (hi : i=0∨i=1)
    (hd : Centered A B d i) : Centered (swapA A) (swapB B) d i := by
  have hw : ∀i : Fin 4,(fun _ : Fin 4=>(1:K)) i≠0 := fun i=>one_ne_zero
  apply (chart_centered_iff A B swap23 (fun _=>1) hw d i).mpr
  rcases hi with h|h <;> subst i <;> simpa using hd

theorem swapped_target {t : K} (ht : t≠0) {d : J} {j : Fin 4}
    (hshape : ∃c : K,c≠0∧∀k,A k d=c*(P.z k-P.z (swap23 j))) :
    ∃c : K,c≠0∧∀k,swapA A k d=c*((P.swapped t ht).z k-(P.swapped t ht).z j) := by
  obtain ⟨c,hc,ha⟩:=hshape
  refine ⟨c*t,mul_ne_zero hc ht,fun k=>?_⟩
  simp [swapA,ha,swapped_z]
  field_simp [ht] <;> ring

include P in theorem swapped_minimum (hMin : MinimumFailure A B) :
    MinimumFailure (swapA A) (swapB B) :=
  chart_minimum A B hMin swap23 (fun _=>1) (fun _=>one_ne_zero)

include P in theorem swapped_triple (hTriple : AllActiveTripleZero A B) :
    AllActiveTripleZero (swapA A) (swapB B) := by
  intro g h d hg hh hd
  have hw : ∀i : Fin 4,(fun _ : Fin 4=>(1:K)) i≠0 := fun i=>one_ne_zero
  change tripleTerm (chartB B swap23 (fun _=>1)*chartA A swap23 (fun _=>1)) g h d=0
  rw [chart_gram A B swap23 _ hw]
  exact hTriple g h d ((chart_active_iff A B swap23 _ hw g).mp hg)
    ((chart_active_iff A B swap23 _ hw h).mp hh)
    ((chart_active_iff A B swap23 _ hw d).mp hd)

theorem inv_not_one {t : K} (ht : t≠0) (ht1 : t≠1) : t⁻¹≠1 := by
  intro h
  have he := inv_mul_cancel₀ ht
  rw [h,one_mul] at he
  exact ht1 he

/-- The common target is singleton3 instead of singleton2: the actual
coordinate swap and affine normalization reduce to the checked
same-target branch without changing the underlying identity. -/
theorem no_same_target_three (hMin : MinimumFailure A B)
    (t : K) (ht : t≠0) (ht1 : t≠1)
    (h0 : P.z 0=0) (h1 : P.z 1=0) (h2 : P.z 2=1) (h3 : P.z 3=t)
    {g h : J} (hg : Centered A B g 0) (hh : Centered A B h 1)
    (ha : ∃c : K,c≠0∧∀k,A k g=c*(P.z k-P.z 3))
    (hb : ∃c : K,c≠0∧∀k,A k h=c*(P.z k-P.z 3)) : False := by
  obtain ⟨z0,z1,z2,z3⟩:=P.swapped_vals ht h0 h1 h2 h3
  exact no_double_same_target (swapA A) (swapB B) (P.swapped_minimum hMin)
    (P.swapped t ht) t⁻¹ (inv_ne_zero ht) (inv_not_one ht ht1) z0 z1 z2 z3
    (P.swapped_center (Or.inl rfl) hg) (P.swapped_center (Or.inr rfl) hh)
    (P.swapped_target ht (j:=2) (by simpa using ha))
    (P.swapped_target ht (j:=2) (by simpa using hb))

/-- A chosen donor on a duplicate coordinate targets one of the two
singleton coordinate classes, never its own duplicate class. -/
theorem duplicate_targets {t : K}
    (h0 : P.z 0=0) (h1 : P.z 1=0) (h2 : P.z 2=1) (h3 : P.z 3=t)
    {g : J} {i : Fin 4} (hi : i=0∨i=1) (hg : Centered A B g i) :
    (∃c : K,c≠0∧∀k,A k g=c*(P.z k-P.z 2))∨
    (∃c : K,c≠0∧∀k,A k g=c*(P.z k-P.z 3)) := by
  obtain ⟨j,k,c,hj,hjk,hc,hc'⟩:=P.column_shape g (hg.active A B)
  have hji : j=i := hg.2 j hj.1
  subst j
  have hzi : P.z i=0 := hi.elim (fun h=>h.symm ▸ h0) (fun h=>h.symm ▸ h1)
  fin_cases k
  · exact False.elim (hjk (hzi.trans h0.symm))
  · exact False.elim (hjk (hzi.trans h1.symm))
  · exact Or.inl ⟨c,hc,hc'⟩
  · exact Or.inr ⟨c,hc,hc'⟩

end NormalizedPlane
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.rowPerm
#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.no_same_target_three
#print axioms SafeSerialFour.FinalRanks.NormalizedPlane.duplicate_targets
