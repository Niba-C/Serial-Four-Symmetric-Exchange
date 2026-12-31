import SafeSerialFour.PairKernel

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K : Type*} [Field K]

namespace PairData

def rowPerm (C : PairData K) (e : Equiv.Perm (Fin 4)) : PairData K :=
  ⟨C.a ∘ e,C.b ∘ e,C.c ∘ e,C.d ∘ e⟩

def swapFactors (C : PairData K) : PairData K := ⟨C.b,C.a,C.d,C.c⟩
def swapLabels (C : PairData K) : PairData K := ⟨C.c,C.d,C.a,C.b⟩

@[simp] theorem perm_alpha (C : PairData K) (e : Equiv.Perm (Fin 4)) (i) :
    (C.rowPerm e).alpha i = C.alpha (e i) := rfl
@[simp] theorem perm_beta (C : PairData K) (e : Equiv.Perm (Fin 4)) (i) :
    (C.rowPerm e).beta i = C.beta (e i) := rfl
@[simp] theorem perm_weight (C : PairData K) (e : Equiv.Perm (Fin 4)) (i j) :
    (C.rowPerm e).pairWeight i j = C.pairWeight (e i) (e j) := rfl
@[simp] theorem perm_active (C : PairData K) (e : Equiv.Perm (Fin 4)) (i) :
    (C.rowPerm e).Active i ↔ C.Active (e i) := Iff.rfl
@[simp] theorem perm_reach (C : PairData K) (e : Equiv.Perm (Fin 4)) (i j) :
    (C.rowPerm e).Reach i j ↔ C.Reach (e i) (e j) := Iff.rfl

@[simp] theorem swapFactors_alpha (C : PairData K) (i) :
    C.swapFactors.alpha i = C.alpha i := by unfold swapFactors alpha; ring
@[simp] theorem swapFactors_beta (C : PairData K) (i) :
    C.swapFactors.beta i = C.beta i := by unfold swapFactors beta; ring
@[simp] theorem swapFactors_weight (C : PairData K) (i j) :
    C.swapFactors.pairWeight i j = C.pairWeight i j := by
  unfold swapFactors pairWeight minorA minorB
  ring
@[simp] theorem swapFactors_active (C : PairData K) (i) :
    C.swapFactors.Active i ↔ C.Active i := by simp [Active]
@[simp] theorem swapFactors_reach (C : PairData K) (i j) :
    C.swapFactors.Reach i j ↔ C.Reach i j := by simp [Reach]

@[simp] theorem swapLabels_alpha (C : PairData K) (i) :
    C.swapLabels.alpha i = C.beta i := rfl
@[simp] theorem swapLabels_beta (C : PairData K) (i) :
    C.swapLabels.beta i = C.alpha i := rfl
@[simp] theorem swapLabels_weight (C : PairData K) (i j) :
    C.swapLabels.pairWeight i j = C.pairWeight i j := by
  unfold swapLabels pairWeight minorA minorB
  ring
@[simp] theorem swapLabels_active (C : PairData K) (i) :
    C.swapLabels.Active i ↔ C.Active i := by simp [Active,or_comm]
@[simp] theorem swapLabels_reach (C : PairData K) (i j) :
    C.swapLabels.Reach i j ↔ C.Reach i j := by simp [Reach]

def permU (U : Matrix (Fin 2) (Fin 4) K) (e : Equiv.Perm (Fin 4)) :
    Matrix (Fin 2) (Fin 4) K := fun i j => U i (e j)
def permV (V : Matrix (Fin 4) (Fin 2) K) (e : Equiv.Perm (Fin 4)) :
    Matrix (Fin 4) (Fin 2) K := fun i j => V (e i) j

def axisU (U : Matrix (Fin 2) (Fin 4) K) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => U (Equiv.swap 0 1 i) j
def axisV (V : Matrix (Fin 4) (Fin 2) K) : Matrix (Fin 4) (Fin 2) K :=
  fun i j => V i (Equiv.swap 0 1 j)

def flipU (V : Matrix (Fin 4) (Fin 2) K) : Matrix (Fin 2) (Fin 4) K :=
  axisU V.transpose
def flipV (U : Matrix (Fin 2) (Fin 4) K) : Matrix (Fin 4) (Fin 2) K :=
  axisV U.transpose

variable {C : PairData K} {U : Matrix (Fin 2) (Fin 4) K}
  {V : Matrix (Fin 4) (Fin 2) K}

theorem perm_kernel (H : C.Kernel U V) (e : Equiv.Perm (Fin 4)) :
    (C.rowPerm e).Kernel (permU U e) (permV V e) := by
  obtain ⟨ha,hc,hb,hd⟩ := H
  constructor
  · funext i
    change (∑ j, U i (e j) * C.a (e j)) = 0
    rw [Equiv.sum_comp e (fun j => U i j * C.a j)]
    exact congrFun ha i
  constructor
  · funext i
    change (∑ j, U i (e j) * C.c (e j)) = 0
    rw [Equiv.sum_comp e (fun j => U i j * C.c j)]
    exact congrFun hc i
  constructor
  · funext i
    change (∑ j, C.b (e j) * V (e j) i) = 0
    rw [Equiv.sum_comp e (fun j => C.b j * V j i)]
    exact congrFun hb i
  · funext i
    change (∑ j, C.d (e j) * V (e j) i) = 0
    rw [Equiv.sum_comp e (fun j => C.d j * V j i)]
    exact congrFun hd i

theorem perm_complements (H : C.Complements U V) (e : Equiv.Perm (Fin 4)) :
    (C.rowPerm e).Complements (permU U e) (permV V e) := by
  intro i j k l hij hik hil hjk hjl hkl
  exact H (e i) (e j) (e k) (e l) (e.injective.ne hij) (e.injective.ne hik)
    (e.injective.ne hil) (e.injective.ne hjk) (e.injective.ne hjl) (e.injective.ne hkl)

theorem perm_mul (e : Equiv.Perm (Fin 4)) : permU U e * permV V e = U*V := by
  ext i j
  change (∑ k, U i (e k) * V (e k) j) = ∑ k, U i k * V k j
  exact Equiv.sum_comp e (fun k => U i k * V k j)

theorem axis_kernel (H : C.Kernel U V) : C.Kernel (axisU U) (axisV V) := by
  obtain ⟨ha,hc,hb,hd⟩ := H
  exact ⟨funext (fun i => congrFun ha (Equiv.swap 0 1 i)),
    funext (fun i => congrFun hc (Equiv.swap 0 1 i)),
    funext (fun i => congrFun hb (Equiv.swap 0 1 i)),
    funext (fun i => congrFun hd (Equiv.swap 0 1 i))⟩

theorem axis_compatible (i j : Fin 4) :
    Compatible2 (axisU U) (axisV V) i j ↔ Compatible2 U V i j := by
  have ha : detA2 (axisU U) i j = -detA2 U i j := by
    unfold detA2 axisU
    simp [Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  have hb : detB2 (axisV V) i j = -detB2 V i j := by
    unfold detB2 axisV
    simp [Equiv.swap_apply_left,Equiv.swap_apply_right]
  simp [Compatible2,ha,hb]

theorem axis_complements (H : C.Complements U V) :
    C.Complements (axisU U) (axisV V) := by
  intro i j k l hi hj hk hl hm hn
  rw [axis_compatible]
  exact H i j k l hi hj hk hl hm hn

theorem axis_mul (i j : Fin 2) :
    (axisU U * axisV V) i j = (U*V) (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := rfl

theorem axis_det : (axisU U * axisV V).det = (U*V).det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp [axis_mul]
  ring

theorem axis_off01 {i : Fin 4} (h : Off10 U V i) : Off01 (axisU U) (axisV V) i := by
  simpa [Off01,Off10,axisU,axisV,and_comm,and_left_comm,and_assoc] using h

theorem axis_off10 {i : Fin 4} (h : Off01 U V i) : Off10 (axisU U) (axisV V) i := by
  simpa [Off01,Off10,axisU,axisV,and_comm,and_left_comm,and_assoc] using h

theorem transpose_kernel (H : C.Kernel U V) :
    C.swapFactors.Kernel V.transpose U.transpose := by
  obtain ⟨ha,hc,hb,hd⟩ := H
  constructor
  ·
    simpa [swapFactors,Matrix.mulVec_transpose] using hb
  constructor
  · simpa [swapFactors,Matrix.mulVec_transpose] using hd
  constructor
  · simpa [swapFactors,←Matrix.mulVec_transpose] using ha
  · simpa [swapFactors,←Matrix.mulVec_transpose] using hc

theorem transpose_complements (H : C.Complements U V) :
    C.swapFactors.Complements V.transpose U.transpose := by
  intro i j k l hi hj hk hl hm hn
  simp only [swapFactors_weight]
  have h := H i j k l hi hj hk hl hm hn
  rw [h]
  simp [Compatible2,detA2,detB2,and_comm,mul_comm]

theorem flip_kernel (H : C.Kernel U V) : C.swapFactors.Kernel (flipU V) (flipV U) :=
  axis_kernel (transpose_kernel H)

theorem flip_complements (H : C.Complements U V) :
    C.swapFactors.Complements (flipU V) (flipV U) :=
  axis_complements (transpose_complements H)

theorem flip_mul (i j : Fin 2) :
    (flipU V * flipV U) i j = (U*V) (Equiv.swap 0 1 j) (Equiv.swap 0 1 i) := by
  rw [flipU,flipV,axis_mul]
  simp [←Matrix.transpose_mul]

theorem flip_det : (flipU V * flipV U).det = (U*V).det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp [flip_mul]
  ring

theorem flip_off01 {i : Fin 4} (h : Off01 U V i) : Off01 (flipU V) (flipV U) i := by
  simpa [Off01,flipU,flipV,axisU,axisV,and_comm,and_left_comm,and_assoc] using h

theorem flip_off10 {i : Fin 4} (h : Off10 U V i) : Off10 (flipU V) (flipV U) i := by
  simpa [Off10,flipU,flipV,axisU,axisV,and_comm,and_left_comm,and_assoc] using h

theorem swapLabels_kernel (H : C.Kernel U V) : C.swapLabels.Kernel U V :=
  ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩

theorem swapLabels_complements (H : C.Complements U V) :
    C.swapLabels.Complements U V := by
  intro i j k l hi hj hk hl hm hn
  simpa using H i j k l hi hj hk hl hm hn

namespace UniqueChart
variable (H : UniqueChart C U V)
include H

theorem flip : UniqueChart C.swapFactors (flipU V) (flipV U) := by
  refine ⟨flip_kernel H.kernel,flip_complements H.comp,flip_off01 H.off2,
    flip_off10 H.off3,?_,?_,?_,?_,?_⟩
  · simpa [flip_mul] using H.tri
  · simpa [flip_det] using H.det
  · simpa [flipU,flipV,axisU,axisV,mul_comm] using H.cross0
  · simpa using H.reach01
  · intro i j hij
    exact H.unique i j (by simpa using hij)

theorem swapLabels_chart : UniqueChart C.swapLabels U V :=
  ⟨swapLabels_kernel H.kernel,swapLabels_complements H.comp,H.off2,H.off3,
    H.tri,H.det,H.cross0,by simpa using H.reach01,
    fun i j h => H.unique i j (by simpa using h)⟩

theorem unique_activity :
    (C.alpha 0 ≠ 0 ∧ ∀ i, C.beta i = 0) ∨
      (C.beta 0 ≠ 0 ∧ ∀ i, C.alpha i = 0) := by
  rcases mul_eq_zero.mp H.cross1_zero with h | h
  · exact H.unique_activity_of_bzero h
  · have hh : flipU V 1 1 = 0 := by simpa [flipU,axisU] using h
    simpa using H.flip.unique_activity_of_bzero hh

end UniqueChart
end PairData
end
end SafeSerialFour

#print axioms SafeSerialFour.PairData.UniqueChart.unique_activity
#print axioms SafeSerialFour.PairData.perm_complements
