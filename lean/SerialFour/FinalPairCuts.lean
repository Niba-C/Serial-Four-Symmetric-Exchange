import SerialFour.DenseO2Patterns
import SerialFour.PairViable
import SerialFour.CharThreeScalar
import SerialFour.FinalPartner
import SerialFour.Source33Star

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem reach_transpose {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h : J} {i j : Fin 4} (hr : (framePair A B g h).Reach i j) :
    (framePair B.transpose A.transpose g h).Reach i j := by
  simpa [PairData.Reach,PairData.pairWeight,PairData.minorA,PairData.minorB,
    PairData.Active,PairData.alpha,PairData.beta,framePair,Matrix.transpose_apply,mul_comm] using hr

theorem no_disjoint_reach_B [CharP K 3] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {g d : J} (E : PairEndpoint A B g d)
    {c i j l : Fin 4} (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hcB : B g c=0) (hiB : B g i≠0) (hjB : B g j≠0) (hlB : B g l≠0)
    (h1 : (framePair A B g d).Reach c i) (h2 : (framePair A B g d).Reach j l) : False := by
  have hgne : g≠d := by
    intro he
    subst d
    exact h1.1 (by simp [PairData.pairWeight,PairData.minorA,framePair,mul_comm])
  have hv : PairViable A B g d := ⟨E.f,E.detA,E.detB,⟨0,E.first⟩,⟨1,E.second⟩⟩
  obtain ⟨F⟩ := pairEndpoint_of_viable hgne (pairViable_transpose.mpr hv)
  exact Source33.no_disjoint_reach B.transpose A.transpose F
    (minimum_noFlag _ _ (minimum_transpose A B hMin)) hci hcj hcl hij hil hjl
    hcB hiB hjB hlB (reach_transpose h1) (reach_transpose h2)

theorem kernel_star_minorB {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g d : J} {U : Matrix (Fin 2) (Fin 4) K} {V : Matrix (Fin 4) (Fin 2) K}
    (hk : (framePair A B g d).Kernel U V) {c i j l : Fin 4}
    (hci : c≠i) (hcj : c≠j) (hcl : c≠l) (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hi : Off01 U V i) (hj : Off01 U V j) (hl : Off10 U V l)
    (hminor : (framePair A B g d).minorB c l≠0) : False := by
  have h1 := congrFun hk.2.2.1 0
  have h2 := congrFun hk.2.2.2 0
  change (∑ r : Fin 4,B g r*V r 0)=0 at h1
  change (∑ r : Fin 4,B d r*V r 0)=0 at h2
  rw [sum_four_distinct _ hci hcj hcl hij hil hjl,hi.2.2.1,hj.2.2.1,mul_zero,mul_zero,add_zero,add_zero] at h1 h2
  have hz : V l 0*((framePair A B g d).minorB c l)=0 := by
    change V l 0*(B g c*B d l-B g l*B d c)=0
    linear_combination B g c*h2-B d c*h1
  exact mul_ne_zero hl.2.2.1 hminor hz

theorem no_star_minorB [CharP K 3] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g d : J} (E : PairEndpoint A B g d) (hNo : ¬SerialFlag A B)
    {c i j l : Fin 4} (hci : c≠i) (hcj : c≠j) (hcl : c≠l)
    (hij : i≠j) (hil : i≠l) (hjl : j≠l)
    (hi : (framePair A B g d).Reach c i) (hj : (framePair A B g d).Reach c j)
    (hm : (framePair A B g d).minorB c l≠0) : False := by
  have h1 := E.reach_off_pair hNo c i j l hci hcj hcl hij hil hjl hi
  have h2 := E.reach_off_pair hNo c j i l hcj hci hcl (Ne.symm hij) hjl hil hj
  rcases h1 with H|H
  · have I : Off01 E.U E.V i := by
      rcases h2 with H'|H'
      · exact H'.1
      · exact False.elim (PairData.off01_not_off10 H'.2 H.2)
    exact kernel_star_minorB E.kernel hci hcj hcl hij hil hjl I H.1 H.2 hm
  · have I : Off10 E.U E.V i := by
      rcases h2 with H'|H'
      · exact False.elim (PairData.off01_not_off10 H.2 H'.2)
      · exact H'.1
    exact kernel_star_minorB (PairData.axis_kernel E.kernel) hci hcj hcl hij hil hjl
      (PairData.axis_off01 I) (PairData.axis_off01 H.1) (PairData.axis_off10 H.2) hm

theorem no_triangle_reach_A [CharP K 3]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g d : J} (E : PairEndpoint A B g d) (hNo : ¬SerialFlag A B)
    {i j k l : Fin 4} (hij : i≠j) (hik : i≠k) (hil : i≠l)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hr1 : (framePair A B g d).Reach i j)
    (hr2 : (framePair A B g d).Reach i k)
    (hr3 : (framePair A B g d).Reach j k)
    (hl : A l g≠0) : False := by
  have h1 := E.reach_off_pair hNo i j k l hij hik hil hjk hjl hkl hr1
  have h2 := E.reach_off_pair hNo i k j l hik hij hil (Ne.symm hjk) hkl hjl hr2
  have h3 := E.reach_off_pair hNo j k i l hjk (Ne.symm hij) hjl (Ne.symm hik) hkl hil hr3
  have contra (U : Matrix (Fin 2) (Fin 4) K) (V : Matrix (Fin 4) (Fin 2) K)
      (hk : (framePair A B g d).Kernel U V)
      (hi : Off01 U V i) (hj : Off01 U V j) (hk' : Off01 U V k) (hl' : Off10 U V l) : False := by
    have he := congrFun hk.1 1
    change (∑ r : Fin 4,U 1 r*A r g)=0 at he
    rw [sum_four_distinct _ hij hik hil hjk hjl hkl,hi.2.1,hj.2.1,hk'.2.1,
      zero_mul,zero_mul,zero_mul,zero_add,zero_add,zero_add] at he
    exact mul_ne_zero hl'.2.1 hl he
  rcases h1 with H|H
  · have hj : Off01 E.U E.V j := by
      rcases h2 with H'|H'
      · exact H'.1
      · exact False.elim (PairData.off01_not_off10 H'.2 H.2)
    have hi : Off01 E.U E.V i := by
      rcases h3 with H'|H'
      · exact H'.1
      · exact False.elim (PairData.off01_not_off10 H'.2 H.2)
    exact contra E.U E.V E.kernel hi hj H.1 H.2
  · have hj : Off10 E.U E.V j := by
      rcases h2 with H'|H'
      · exact False.elim (PairData.off01_not_off10 H.2 H'.2)
      · exact H'.1
    have hi : Off10 E.U E.V i := by
      rcases h3 with H'|H'
      · exact False.elim (PairData.off01_not_off10 H.2 H'.2)
      · exact H'.1
    exact contra (PairData.axisU E.U) (PairData.axisV E.V) (PairData.axis_kernel E.kernel)
      (PairData.axis_off01 hi) (PairData.axis_off01 hj) (PairData.axis_off01 H.1) (PairData.axis_off10 H.2)

end
end SerialFour

#print axioms SerialFour.no_disjoint_reach_B
#print axioms SerialFour.no_star_minorB
#print axioms SerialFour.no_triangle_reach_A
