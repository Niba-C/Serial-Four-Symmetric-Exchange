import SerialFour.NoPure
import SerialFour.CharThreeScalar
import SerialFour.N2FinalMain
import SerialFour.ActiveCollapse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

abbrev Vec := Fin 4→K

def colSpace : Submodule K (Vec (K:=K)) :=
  Submodule.span K (Set.range (columnBlock A (activeSet A B)).col)
def rowSpace : Submodule K (Vec (K:=K)) :=
  Submodule.span K (Set.range (rowBlock B (activeSet A B)).row)

theorem col_mem {d : J} (hd : IsActive A B d) :
    (fun i=>A i d)∈colSpace A B :=
  Submodule.subset_span ⟨⟨d,(mem_activeSet A B d).mpr hd⟩,rfl⟩

theorem row_mem {d : J} (hd : IsActive A B d) :
    (fun i=>B d i)∈rowSpace A B :=
  Submodule.subset_span ⟨⟨d,(mem_activeSet A B d).mpr hd⟩,rfl⟩

theorem col_rank_eq : Module.finrank K (colSpace A B)=(columnBlock A (activeSet A B)).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm

theorem row_rank_eq : Module.finrank K (rowSpace A B)=(rowBlock B (activeSet A B)).rank :=
  (Matrix.rank_eq_finrank_span_row _).symm

theorem Centered.active {d : J} {i : Fin 4} (h : Centered A B d i) : IsActive A B d :=
  ⟨i,(mul_ne_zero_iff.mp h.1).1,(mul_ne_zero_iff.mp h.1).2⟩

theorem N1Frame.noO (hN1 : N1Frame A B) (d : J) (hd : IsActive A B d) :
    (B*A) d d≠0 := by
  obtain ⟨i,hi⟩ := hN1 d hd
  exact centered_trace_ne A B hi

theorem activeSet_transpose : activeSet B.transpose A.transpose=activeSet A B := by
  classical
  ext d
  simp only [mem_activeSet]
  change (∃ i,B d i≠0∧A i d≠0) ↔ (∃ i,A i d≠0∧B d i≠0)
  constructor <;> rintro ⟨i,hi,hj⟩ <;> exact ⟨i,hj,hi⟩

theorem colSpace_transpose : colSpace B.transpose A.transpose=rowSpace A B := by
  unfold colSpace rowSpace
  rw [activeSet_transpose A B]
  rfl

theorem rowSpace_transpose : rowSpace B.transpose A.transpose=colSpace A B := by
  unfold colSpace rowSpace
  rw [activeSet_transpose A B]
  rfl

theorem N1Frame_transpose (hN1 : N1Frame A B) : N1Frame B.transpose A.transpose := by
  intro d hd
  obtain ⟨j,hjA,hjB⟩ := hd
  obtain ⟨i,hi⟩ := hN1 d ⟨j,hjB,hjA⟩
  refine ⟨i,by simpa [mul_comm] using hi.1,?_⟩
  intro j hj
  exact hi.2 j (by simpa [mul_comm] using hj)

theorem centered_col_no_dense [CharP K 3] (hMin : MinimumFailure A B)
    {d : J} {i : Fin 4} (h : Centered A B d i) :
    ∃ k,A k d=0 := by
  obtain ⟨⟨j,hji,hAj⟩,⟨k,hki,hBk⟩⟩ :=
    minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp h.1).1 (mul_ne_zero_iff.mp h.1).2
  refine ⟨k,?_⟩
  by_contra hn
  exact hki (h.2 k (mul_ne_zero hn hBk))

theorem col_rank_ge_two [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) : 2≤Module.finrank K (colSpace A B) := by
  classical
  obtain ⟨g,hg⟩ := centered_exists A B hMin.1 hN1 0
  let v : Vec := fun i=>A i g
  have hv : v≠0 := by
    intro he
    exact (mul_ne_zero_iff.mp hg.1).1 (congrFun he 0)
  have hMem := col_mem A B (hg.active A B)
  have hsub : (K∙v)≤colSpace A B := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hMem
  have hRank : Module.finrank K (K∙v)=1 := finrank_span_singleton hv
  by_contra hn
  have hEq := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  obtain ⟨i,hi⟩ := centered_col_no_dense A B hMin hg
  obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 i
  have hD := col_mem A B (hd.active A B)
  rw [←hEq] at hD
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hD
  have hh := congrFun ha i
  change a*A i g=A i d at hh
  exact (mul_ne_zero_iff.mp hd.1).1 (by rw [←hh,hi,mul_zero])

theorem row_rank_ge_two [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) : 2≤Module.finrank K (rowSpace A B) := by
  rw [←colSpace_transpose A B]
  exact col_rank_ge_two B.transpose A.transpose (minimum_transpose A B hMin) (N1Frame_transpose A B hN1)

theorem active_rank_sum_le_five [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B)
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0) :
    Module.finrank K (colSpace A B)+Module.finrank K (rowSpace A B)≤5 := by
  have hNN := minimum_trace_pair_zero A B hMin
  let S := activeSet A B
  obtain ⟨g,hg⟩ := centered_exists A B hMin.1 hN1 0
  have hgS : g∈S := (mem_activeSet A B g).mpr (hg.active A B)
  obtain ⟨r,hr,hFact,hRank⟩ := traced_block_rank_one (B*A) S ⟨g,hgS⟩
    (fun d hd=>hN1.noO A B d ((mem_activeSet A B d).mp hd))
    (fun d hd e he=>hNN d e (hN1.noO A B d ((mem_activeSet A B d).mp hd))
      (hN1.noO A B e ((mem_activeSet A B e).mp he)))
    (fun d hd e he f hf=>hTriple d e f ((mem_activeSet A B d).mp hd) ((mem_activeSet A B e).mp he) ((mem_activeSet A B f).mp hf))
  have hProd : (B*A).submatrix (Subtype.val : ↥S→J) (Subtype.val : ↥S→J)=rowBlock B S*columnBlock A S :=
    Matrix.submatrix_mul B A Subtype.val id Subtype.val Function.bijective_id
  rw [hProd] at hRank
  have h := Matrix.rank_mul_ge (rowBlock B S) (columnBlock A S)
  rw [hRank,Fintype.card_fin] at h
  rw [col_rank_eq,row_rank_eq]
  change (columnBlock A S).rank+(rowBlock B S).rank≤5
  omega

theorem active_rank_cases [CharP K 3] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B)
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0) :
    (Module.finrank K (colSpace A B)=2 ∧ Module.finrank K (rowSpace A B)=2) ∨
    (Module.finrank K (colSpace A B)=2 ∧ Module.finrank K (rowSpace A B)=3) ∨
    (Module.finrank K (colSpace A B)=3 ∧ Module.finrank K (rowSpace A B)=2) := by
  have hA := col_rank_ge_two A B hMin hN1
  have hB := row_rank_ge_two A B hMin hN1
  have hSum := active_rank_sum_le_five A B hMin hN1 hTriple
  omega

#print axioms col_rank_ge_two
#print axioms active_rank_cases

end
end SerialFour.FinalRanks
