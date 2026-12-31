import SafeSerialFour.FinalPairCuts

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def pairPlane (x y : Fin 4→K) : Submodule K (Fin 4→K) :=
  Submodule.span K (Set.range (![x,y] : Fin 2→Fin 4→K))

theorem pairPlane_mem_iff (x y z : Fin 4→K) :
    z∈pairPlane x y ↔ ∃ a b : K,∀ i,z i=a*x i+b*y i := by
  unfold pairPlane
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c 0,c 1,fun i=>?_⟩
    have h := congrFun hc i
    simpa [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h.symm
  · rintro ⟨a,b,h⟩
    refine ⟨![a,b],?_⟩
    funext i
    simpa [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (h i).symm

theorem pairPlane_left (x y : Fin 4→K) : x∈pairPlane x y :=
  (pairPlane_mem_iff x y x).mpr ⟨1,0,by simp⟩

theorem pairPlane_right (x y : Fin 4→K) : y∈pairPlane x y :=
  (pairPlane_mem_iff x y y).mpr ⟨0,1,by simp⟩

theorem pairPlane_finrank (x y : Fin 4→K) (hx : x≠0)
    (hn : ¬∃ c : K,∀ i,y i=c*x i) : Module.finrank K (pairPlane x y)=2 := by
  have hl : LinearIndependent K (![x,y] : Fin 2→Fin 4→K) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he (j : Fin 4) : c 0*x j+c 1*y j=0 := by
      have hh := congrFun hc j
      simpa [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hh
    have hc1 : c 1=0 := by
      by_contra hne
      apply hn
      refine ⟨-c 0/c 1,fun j=>?_⟩
      field_simp [hne]
      linear_combination he j
    have hc0 : c 0=0 := by
      by_contra hne
      apply hx
      funext j
      have hh := he j
      rw [hc1,zero_mul,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hne
    fin_cases i
    · exact hc0
    · exact hc1
  unfold pairPlane
  rw [finrank_span_eq_card hl,Fintype.card_fin]

theorem pairPlane_le (x y : Fin 4→K) (S : Submodule K (Fin 4→K)) (hx : x∈S) (hy : y∈S) :
    pairPlane x y≤S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hx
  · exact hy

theorem pairPlane_eval (B : Matrix J (Fin 4) K) (d : J) (x y z : Fin 4→K)
    (a b : K) (hz : ∀ i,z i=a*x i+b*y i) :
    evalRow B d z=a*evalRow B d x+b*evalRow B d y := by
  unfold evalRow
  simp_rw [hz,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem eval_pairPlane_kernel_line (B : Matrix J (Fin 4) K) (d : J)
    (x y v w : Fin 4→K) (hv : v∈pairPlane x y) (hw : w∈pairPlane x y)
    (hvne : v≠0) (hv0 : evalRow B d v=0) (hw0 : evalRow B d w=0)
    (hF : evalRow B d x≠0∨evalRow B d y≠0) :
    ∃ c : K,∀ i,w i=c*v i := by
  obtain ⟨a,b,hv'⟩ := (pairPlane_mem_iff x y v).mp hv
  obtain ⟨c,e,hw'⟩ := (pairPlane_mem_iff x y w).mp hw
  have h1 := pairPlane_eval B d x y v a b hv'
  have h2 := pairPlane_eval B d x y w c e hw'
  rw [hv0] at h1
  rw [hw0] at h2
  rcases hF with hx|hy
  · have hb : b≠0 := by
      intro hz
      have ha : a=0 := by rw [hz,zero_mul,add_zero] at h1; exact (mul_eq_zero.mp h1.symm).resolve_right hx
      apply hvne
      funext i
      simp [hv' i,ha,hz]
    have he : c*b=e*a := by
      have hh : (c*b-e*a)*evalRow B d x=0 := by linear_combination e*h1-b*h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hx)
    refine ⟨e/b,fun i=>?_⟩
    rw [hw' i,hv' i]
    field_simp [hb]
    linear_combination x i*he
  · have ha : a≠0 := by
      intro hz
      have hb : b=0 := by rw [hz,zero_mul,zero_add] at h1; exact (mul_eq_zero.mp h1.symm).resolve_right hy
      apply hvne
      funext i
      simp [hv' i,hb,hz]
    have he : e*a=c*b := by
      have hh : (e*a-c*b)*evalRow B d y=0 := by linear_combination c*h1-a*h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hy)
    refine ⟨c/a,fun i=>?_⟩
    rw [hw' i,hv' i]
    field_simp [ha]
    linear_combination y i*he

theorem eval_plane_nonzero (B : Matrix J (Fin 4) K) (d : J) {x y w : Fin 4→K}
    (hw : w∈pairPlane x y) (hn : evalRow B d w≠0) : evalRow B d x≠0∨evalRow B d y≠0 := by
  by_contra h
  push_neg at h
  obtain ⟨a,b,he⟩ := (pairPlane_mem_iff x y w).mp hw
  have hh := pairPlane_eval B d x y w a b he
  exact hn (by simpa [h.1,h.2] using hh)

theorem pairColSpan_eq (A : Matrix (Fin 4) J K) (S : Finset J) {g h : J}
    (hg : g∈S) (hh : h∈S) (hRank : (columnBlock A S).rank=2)
    (hne : (fun i=>A i g)≠0)
    (hInd : ¬∃ c : K,∀ i,A i h=c*A i g) :
    colSpan A S=pairPlane (fun i=>A i g) (fun i=>A i h) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    (pairPlane_le _ _ _ (column_mem_colSpan A S hg) (column_mem_colSpan A S hh))
  unfold colSpan
  rw [pairPlane_finrank _ _ hne hInd,←Matrix.rank_eq_finrank_span_cols,hRank]

theorem row_mem_rowSpan (B : Matrix J (Fin 4) K) (S : Finset J) {d : J} (hd : d∈S) :
    (fun i=>B d i)∈rowSpan B S := Submodule.subset_span ⟨⟨d,hd⟩,rfl⟩

theorem pairRowSpan_eq (B : Matrix J (Fin 4) K) (S : Finset J) {g h : J}
    (hg : g∈S) (hh : h∈S) (hRank : (rowBlock B S).rank=2)
    (hne : (fun i=>B g i)≠0)
    (hInd : ¬∃ c : K,∀ i,B h i=c*B g i) :
    rowSpan B S=pairPlane (fun i=>B g i) (fun i=>B h i) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    (pairPlane_le _ _ _ (row_mem_rowSpan B S hg) (row_mem_rowSpan B S hh))
  unfold rowSpan
  rw [pairPlane_finrank _ _ hne hInd,←Matrix.rank_eq_finrank_span_row,hRank]

end
end SafeSerialFour

#print axioms SafeSerialFour.eval_pairPlane_kernel_line
#print axioms SafeSerialFour.pairColSpan_eq
#print axioms SafeSerialFour.pairRowSpan_eq
