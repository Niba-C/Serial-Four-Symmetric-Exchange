import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33KindK
import SerialFour.TripleResidual

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem L_R_cycle {g d p : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ q, pairTerm (B*A) g q = 0)
    (hd : IsL A d) (hp : IsR B p) (hc : (B*A) d p ≠ 0) :
    tripleTerm (B*A) g d p ≠ 0 := by
  have hXd := (L_R_disjoint A B h hPair d).resolve_left hd
  have hyp := (L_R_disjoint A B h hPair p).resolve_right hp
  unfold tripleTerm
  rw [shape_trace A B h,forward_cross A B h d,backward_cross A B h d,
    forward_cross A B h p,backward_cross A B h p,hXd,hyp]
  simp
  exact ⟨⟨⟨h.gamma_ne,hd⟩,hc⟩,hp⟩

theorem typeK_L_Z [CharP K 3] {g p d : J} {γ : K}
    (h : Shape A B g γ) (hp : TypeK A B p) (hAB : A*B=1) (hNo : ¬ SerialFlag A B)
    (hPair : ∀ q,pairTerm (B*A) g q=0) (hProp : KindKProperties A B)
    (hd : IsL A d) (hz : Z B d≠0) :
    u A d=y A d ∧ W B d=0 ∧ v A d=0 := by
  have hyu : y A d-u A d=0 := by
    by_contra hn
    exact hz (hProp.no21 d hn)
  have hu : u A d=y A d := (sub_eq_zero.mp hyu).symm
  have hu' : u A d≠0 := by rwa [hu]
  have hx := (L_R_disjoint A B h hPair d).resolve_left hd
  have hW : W B d=0 := by
    have hh := (hProp.pureB d ⟨Or.inl (neg_ne_zero.mpr hu'),Or.inl hz⟩).resolve_left hz
    rw [hx,zero_sub,neg_eq_zero] at hh
    exact hh
  have hpR : IsR B p := by simp [IsR,X,hp.b0,hp.b1,hp.b2]
  have hc : (B*A) d p≠0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_four,hp.a1,hp.a2,hp.a3]
    simp only [mul_zero,zero_add,add_zero]
    intro he
    apply mul_ne_zero (neg_ne_zero.mpr hz) hp.a0
    unfold Z
    linear_combination he
  have ht := L_R_cycle A B h hPair hd hpR hc
  obtain ⟨q,h4⟩ := tripleEndpoint_exists A B hAB ht
  have ha : (A.submatrix (![1,2,3] : Fin 3→Fin 4) ![g,d,p]).det = -(u A d*A 0 p) := by
    rw [Matrix.det_fin_three]
    simp [h.a1,h.a2,h.a3,hp.a1,hp.a2,hp.a3,u]
    ring
  have hb : (B.submatrix (![g,d,p] : Fin 3→J) ![1,2,3]).det = γ*B p 2*Z B d := by
    rw [Matrix.det_fin_three]
    have hh : B d 1= -B d 0 := by
      unfold X at hx
      change B d 2=0 at hW
      rw [hW,add_zero] at hx
      linear_combination hx
    simp [h.b1,h.b2,h.b3,hp.b1,hp.b3,hh,Z]
    ring
  have h3 : PairedTriple A B 1 2 3 g d p :=
    ⟨ha.symm ▸ neg_ne_zero.mpr (mul_ne_zero hu' hp.a0),hb.symm ▸ mul_ne_zero (mul_ne_zero h.gamma_ne hp.b2) hz⟩
  have hLocal := pairedTriple_no_localReach A B hNo (i:=1) (j:=2) (k:=3) (l:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3 h4
  let C : Matrix (Fin 3) (Fin 3) K := A.submatrix ![1,2,3] ![g,d,p]
  let D : Matrix (Fin 3) (Fin 3) K := B.submatrix ![g,d,p] ![1,2,3]
  have ha0 : C 0 0*D 0 0≠0 := by simp [C,D,h.a1,h.b1,h.gamma_ne]
  have hOpp := residualTriple_opposite C D h3.1 h3.2 ha0 hLocal
  have hA00 : residualTripleA C 0 0 = u A d := by simp [C,residualTripleA,minorA3,h.a1,h.a2,u]
  have hA10 : residualTripleA C 1 0 = v A d := by simp [C,residualTripleA,minorA3,h.a1,h.a3,v]
  have hOff : Off01 (residualTripleA C) (residualTripleB D) 0 := by
    rcases hOpp with hh|hh
    · exact hh.1
    · exact False.elim (hu' (hA00.symm.trans hh.1.1))
  exact ⟨hu,hW,hA10.symm.trans hOff.2.1⟩

#print axioms L_R_cycle
#print axioms typeK_L_Z

end SerialFour.Source33
