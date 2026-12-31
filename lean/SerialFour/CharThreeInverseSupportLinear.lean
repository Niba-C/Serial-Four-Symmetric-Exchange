import SerialFour.CharThreeSparseSupports
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K : Type*} [Field K]

def support₄ (x : Fin 4→K) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (fun i=>x i≠0)

@[simp] theorem mem_support₄ {x : Fin 4→K} {i : Fin 4} :
    i∈support₄ x ↔ x i≠0 := by
  classical
  simp [support₄]

private theorem card_support₄_pos {x : Fin 4→K} (hne : ∃ i,x i≠0) :
    0<(support₄ x).card := by
  obtain ⟨i,hi⟩ := hne
  exact Finset.card_pos.mpr ⟨i,mem_support₄.mpr hi⟩

private theorem support₄_card_one_dot_ne (x y : Fin 4→K)
    (h : (support₄ x∩support₄ y).card=1) :
    (∑ k : Fin 4,x k*y k)≠0 := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h
  have hmem : k∈support₄ x∩support₄ y := by rw [hk]; simp
  have hx := mem_support₄.mp (Finset.mem_inter.mp hmem).1
  have hy := mem_support₄.mp (Finset.mem_inter.mp hmem).2
  have hsum : (∑ i : Fin 4,x i*y i)=x k*y k := by
    rw [Finset.sum_eq_single k]
    · intro i _ hi
      by_contra hn
      have hmi : i∈support₄ x∩support₄ y :=
        Finset.mem_inter.mpr ⟨mem_support₄.mpr (mul_ne_zero_iff.mp hn).1,
          mem_support₄.mpr (mul_ne_zero_iff.mp hn).2⟩
      rw [hk] at hmi
      exact hi (Finset.mem_singleton.mp hmi)
    · simp
  rw [hsum]
  exact mul_ne_zero hx hy

private theorem dot_zero_not_singleton (x y : Fin 4→K)
    (h : ∑ k : Fin 4,x k*y k=0) :
    (support₄ x∩support₄ y).card≠1 :=
  fun he=>support₄_card_one_dot_ne x y he h

private theorem dot_zero_support_singleton_disjoint (x y : Fin 4→K)
    (hx : (support₄ x).card=1) (hxy : ∑ k : Fin 4,x k*y k=0) :
    Disjoint (support₄ x) (support₄ y) := by
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    support₄ x∩support₄ y⊆support₄ x)
  have hn := dot_zero_not_singleton x y hxy
  have hz : (support₄ x∩support₄ y).card=0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)

private theorem dot_zero_support_pair_subset (x y : Fin 4→K)
    (hx : (support₄ x).card=2) (hy : 3≤(support₄ y).card)
    (hxy : ∑ k : Fin 4,x k*y k=0) :
    support₄ x⊆support₄ y := by
  have hUc : (support₄ x∪support₄ y).card≤4 := by
    simpa using Finset.card_le_univ (support₄ x∪support₄ y)
  have hEq := Finset.card_union_add_card_inter (support₄ x) (support₄ y)
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    support₄ x∩support₄ y⊆support₄ x)
  have hn := dot_zero_not_singleton x y hxy
  have he : (support₄ x∩support₄ y).card=2 := by omega
  have hEq' : support₄ x∩support₄ y=support₄ x :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hEq' ▸ Finset.inter_subset_right

private theorem annihilator_same_small_support_proportional (a x y : Fin 4→K)
    (ha : 3≤(support₄ a).card)
    (hx : 0<(support₄ x).card) (hxs : (support₄ x).card≤2)
    (hEq : support₄ x=support₄ y)
    (hxa : ∑ i : Fin 4,x i*a i=0)
    (hya : ∑ i : Fin 4,y i*a i=0) :
    ∃ c : K,∀ i,y i=c*x i := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hx
  have hxk := mem_support₄.mp hk
  let c := y k/x k
  let w : Fin 4→K := fun i=>y i-c*x i
  have hwk : w k=0 := by
    unfold w c
    rw [div_mul_cancel₀ _ hxk,sub_self]
  have hsub : support₄ w⊆(support₄ x).erase k := by
    intro i hi
    have hwi := mem_support₄.mp hi
    have hne : i≠k := by
      intro he
      subst i
      exact hwi hwk
    refine Finset.mem_erase.mpr ⟨hne,?_⟩
    by_contra hn
    have hz : x i=0 := by
      by_contra hh
      exact hn (mem_support₄.mpr hh)
    have hz' : y i=0 := by
      by_contra hh
      exact hn (hEq.symm ▸ mem_support₄.mpr hh)
    exact hwi (by simp [w,hz,hz'])
  have hCard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hk] at hCard
  have hw0 : w=0 := by
    by_contra hn
    have hPos : 0<(support₄ w).card := by
      apply card_support₄_pos
      by_contra hh
      push_neg at hh
      exact hn (funext hh)
    have hw1 : (support₄ w).card=1 := by omega
    have hx2 : (support₄ x).card=2 := by omega
    have hxa' := dot_zero_support_pair_subset x a hx2 ha hxa
    have hwa : support₄ w⊆support₄ a := (hsub.trans (Finset.erase_subset _ _)).trans hxa'
    have hInt : (support₄ w∩support₄ a).card=1 := by
      rw [Finset.inter_eq_left.mpr hwa,hw1]
    have hdot : ∑ i : Fin 4,w i*a i=0 := by
      unfold w
      simp_rw [sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,hya,hxa,mul_zero,sub_zero]
    exact support₄_card_one_dot_ne w a hInt hdot
  refine ⟨c,fun i=>?_⟩
  exact sub_eq_zero.mp (congrFun hw0 i)

private theorem inverse_row_nonzero (X : Matrix (Fin 4) (Fin 4) K)
    (hX : X.det≠0) (j : Fin 4) : ∃ i,X⁻¹ j i≠0 := by
  by_contra hn
  push_neg at hn
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M j j)
    (Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX))
  simp [Matrix.mul_apply,hn,Matrix.one_apply_eq] at h

private theorem inverse_col_nonzero (Y : Matrix (Fin 4) (Fin 4) K)
    (hY : Y.det≠0) (j : Fin 4) : ∃ i,Y⁻¹ i j≠0 := by
  by_contra hn
  push_neg at hn
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M j j)
    (Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY))
  simp [Matrix.mul_apply,hn,Matrix.one_apply_eq] at h

/-- Inverse rows/columns from three retained inverse labels and a donor
with at least three column coordinates and dense opposite row. Disjoint
corresponding inverse entries imply a pair of nonzero reciprocal offdiagonal
entries of the inverse product. This is the simplified two-support version
of the ordinary complementary-path argument. -/
theorem reciprocal_inverse_entries_from_sparse
    (X Y : Matrix (Fin 4) (Fin 4) K) (hX : X.det≠0) (hY : Y.det≠0)
    (g : Fin 4) (hA : 3≤(support₄ (fun i=>X i g)).card)
    (hB : ∀ i,Y g i≠0)
    (hDis : ∀ j : Fin 4,j≠g→∀ i,X⁻¹ j i*Y⁻¹ i j=0) :
    ∃ i j : Fin 4,i≠g ∧ j≠g ∧ i≠j ∧
      (X⁻¹*Y⁻¹) i j≠0 ∧ (X⁻¹*Y⁻¹) j i≠0 := by
  classical
  let a : Fin 4→K := fun k=>X k g
  let b : Fin 4→K := fun k=>Y g k
  let R : Fin 3→Fin 4→K := fun i k=>X⁻¹ (g.succAbove i) k
  let V : Fin 3→Fin 4→K := fun i k=>Y⁻¹ k (g.succAbove i)
  let RS : Fin 3→Finset (Fin 4) := fun i=>support₄ (R i)
  let VS : Fin 3→Finset (Fin 4) := fun i=>support₄ (V i)
  have hRdot (i : Fin 3) : ∑ k : Fin 4,R i k*a k=0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M (g.succAbove i) g)
      (Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX))
    change (∑ k : Fin 4,R i k*a k)=(1:Matrix (Fin 4) (Fin 4) K) (g.succAbove i) g at h
    rw [Matrix.one_apply_ne (Fin.succAbove_ne _ _)] at h
    exact h
  have hVdot (i : Fin 3) : ∑ k : Fin 4,b k*V i k=0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M g (g.succAbove i))
      (Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY))
    change (∑ k : Fin 4,b k*V i k)=(1:Matrix (Fin 4) (Fin 4) K) g (g.succAbove i) at h
    rw [Matrix.one_apply_ne (Ne.symm (Fin.succAbove_ne _ _))] at h
    exact h
  have hRpos (i : Fin 3) : 0<(RS i).card :=
    card_support₄_pos (inverse_row_nonzero X hX (g.succAbove i))
  have hVpos (i : Fin 3) : 0<(VS i).card :=
    card_support₄_pos (inverse_col_nonzero Y hY (g.succAbove i))
  have hBS : support₄ b=Finset.univ := by
    ext k
    simp [b,hB k]
  have hVtwo (i : Fin 3) : 2≤(VS i).card := by
    by_contra hn
    have hh:=hVpos i
    have hVone : (VS i).card=1 := by omega
    have hInt : (support₄ b∩support₄ (V i)).card=1 := by
      rw [hBS,Finset.univ_inter]
      exact hVone
    exact support₄_card_one_dot_ne b (V i) hInt (hVdot i)
  have hDV (i : Fin 3) : Disjoint (RS i) (VS i) := by
    apply Finset.disjoint_left.mpr
    intro k hR hV
    exact mul_ne_zero (mem_support₄.mp hR) (mem_support₄.mp hV)
      (hDis _ (Fin.succAbove_ne _ _) k)
  have hRcard (i : Fin 3) : 1≤(RS i).card ∧ (RS i).card≤2 := by
    have hEq := Finset.card_union_add_card_inter (RS i) (VS i)
    have hz : RS i∩VS i=∅ := Finset.disjoint_iff_inter_eq_empty.mp (hDV i)
    rw [hz,Finset.card_empty,add_zero] at hEq
    have hLe : (RS i∪VS i).card≤4 := by simpa using Finset.card_le_univ (RS i∪VS i)
    have h1:=hRpos i
    have h2:=hVtwo i
    omega
  have hRS_distinct (i j : Fin 3) (hij : i≠j) : RS i≠RS j := by
    intro he
    obtain ⟨c,hc⟩ := annihilator_same_small_support_proportional a (R i) (R j)
      hA (hRpos i) (hRcard i).2 he (hRdot i) (hRdot j)
    have hInv := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M (g.succAbove j) (g.succAbove j)) hInv
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M (g.succAbove i) (g.succAbove j)) hInv
    change (∑ k : Fin 4,R j k*X k (g.succAbove j))=
      (1 : Matrix (Fin 4) (Fin 4) K) (g.succAbove j) (g.succAbove j) at h1
    rw [Matrix.one_apply_eq] at h1
    change (∑ k : Fin 4,R i k*X k (g.succAbove j))=(1:Matrix (Fin 4) (Fin 4) K) _ _ at h0
    have hs : g.succAbove i≠g.succAbove j := fun hh=>hij (Fin.succAbove_right_injective hh)
    rw [Matrix.one_apply_ne hs] at h0
    simp_rw [hc,mul_assoc] at h1
    rw [←Finset.mul_sum,h0,mul_zero] at h1
    exact one_ne_zero h1.symm
  have hSmall (i : Fin 3) (hi : (RS i).card=1) : Disjoint (RS i) (support₄ a) :=
    dot_zero_support_singleton_disjoint (R i) a hi (hRdot i)
  have hLarge (i : Fin 3) (hi : (RS i).card=2) : RS i⊆support₄ a :=
    dot_zero_support_pair_subset (R i) a hi hA (hRdot i)
  obtain ⟨i,j,hij,hi,hj⟩ := sparse_inverse_support_pair (support₄ a) RS VS
    hA hRcard hVtwo hDV hRS_distinct hSmall hLarge
  exact ⟨g.succAbove i,g.succAbove j,Fin.succAbove_ne _ _,Fin.succAbove_ne _ _,
    (fun he=>hij (Fin.succAbove_right_injective he)),
    support₄_card_one_dot_ne (R i) (V j) hi,
    support₄_card_one_dot_ne (R j) (V i) hj⟩

end
end SerialFour
#print axioms SerialFour.reciprocal_inverse_entries_from_sparse
