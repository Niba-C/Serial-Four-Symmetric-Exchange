import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalPlanes

open Matrix
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Two vectors with a nonzero coordinate minor span a two-dimensional
space containing both. This constructive chart avoids arbitrary choices
of a basis of the ambient function space. -/
theorem rank_two_vec_span (U : Submodule K (Vec (K:=K)))
    (hRank : Module.finrank K U=2)
    {u v : Vec (K:=K)} (hu : u∈U) (hv : v∈U)
    (r s : Fin 4) (hM : u r*v s-u s*v r≠0) :
    ∀ w∈U,∃ a b : K,∀ i,w i=a*u i+b*v i := by
  classical
  let C : Matrix (Fin 4) (Fin 2) K := fun i j=>(![u,v] : Fin 2→Vec) j i
  have hDet : (C.submatrix (![r,s] : Fin 2→Fin 4) id).det≠0 := by
    rw [Matrix.det_fin_two]
    change u r*v s-v r*u s≠0
    simpa [mul_comm] using hM
  have hLo := Matrix.rank_submatrix_le C (![r,s] : Fin 2→Fin 4) id
  rw [Matrix.rank_of_det_ne_zero hDet,Fintype.card_fin] at hLo
  have hHi := Matrix.rank_le_card_width C
  rw [Fintype.card_fin] at hHi
  have hRankC : C.rank=2 := by omega
  have hSub : LinearMap.range C.mulVecLin≤U := by
    rw [Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  have hEq := Submodule.eq_of_le_of_finrank_le hSub (by change Module.finrank K U≤C.rank; omega)
  intro w hw
  rw [←hEq] at hw
  obtain ⟨z,hz⟩ := hw
  refine ⟨z 0,z 1,fun i=>?_⟩
  have hh := congrFun hz i
  change (∑ j : Fin 2,C i j*z j)=w i at hh
  rw [Fin.sum_univ_two] at hh
  rw [←hh]
  change u i*z 0+v i*z 1=_
  ring

/-- The active 2-dimensional column plane cannot contain a pure coordinate
vector. A centered column plus that vector would span the plane; every
other coordinate has an active witness, forcing that centered column to
be dense, contrary to the actual traced no-dense theorem. -/
theorem col_no_basisVec [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (hRank : Module.finrank K (colSpace A B)=2)
    (i : Fin 4) : basisVec (K:=K) i∉colSpace A B := by
  intro hi
  obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 i
  have hdAct := hd.active A B
  obtain ⟨j,hji,hAj⟩ := (minimum_no_pure_active A B hMin (mul_ne_zero_iff.mp hd.1).1 (mul_ne_zero_iff.mp hd.1).2).1
  have hMinor : basisVec (K:=K) i i*A j d-basisVec (K:=K) i j*A i d≠0 := by
    simpa [basisVec,hji] using hAj
  have hSpan := rank_two_vec_span (colSpace A B) hRank hi (col_mem A B hdAct) i j hMinor
  obtain ⟨k,hk⟩ := centered_col_no_dense A B hMin hd
  have hki : k≠i := by intro he; exact (mul_ne_zero_iff.mp hd.1).1 (he ▸ hk)
  obtain ⟨e,he⟩ := centered_exists A B hMin.1 hN1 k
  obtain ⟨a,b,hspan⟩ := hSpan (fun r=>A r e) (col_mem A B (he.active A B))
  exact (mul_ne_zero_iff.mp he.1).1 (by rw [hspan k,hk]; simp [basisVec,hki])

theorem row_no_basisVec [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (hRank : Module.finrank K (rowSpace A B)=2)
    (i : Fin 4) : basisVec (K:=K) i∉rowSpace A B := by
  rw [←colSpace_transpose A B]
  exact col_no_basisVec B.transpose A.transpose (minimum_transpose A B hMin)
    (N1Frame_transpose A B hN1) (by rwa [colSpace_transpose A B]) i

structure PlaneBasis (U : Submodule K (Vec (K:=K))) where
  u : Vec (K:=K)
  v : Vec (K:=K)
  hu : u∈U
  hv : v∈U
  r : Fin 4
  s : Fin 4
  minor : u r*v s-u s*v r≠0
  span : ∀ w∈U,∃ a b : K,∀ i,w i=a*u i+b*v i
  coord_nonzero : ∀ i,u i≠0∨v i≠0

theorem exists_col_basis [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (hRank : Module.finrank K (colSpace A B)=2) :
    ∃ g h : J,IsActive A B g ∧ IsActive A B h ∧
      ∃ P : PlaneBasis (colSpace A B), P.u=(fun i=>A i g) ∧ P.v=(fun i=>A i h) := by
  classical
  obtain ⟨g,hg⟩ := centered_exists A B hMin.1 hN1 0
  let u : Vec := fun i=>A i g
  have hu := col_mem A B (hg.active A B)
  have hUne : u≠0 := fun he=>(mul_ne_zero_iff.mp hg.1).1 (congrFun he 0)
  have hh : ∃ h : J,IsActive A B h ∧ ¬∃ a : K,∀ i,A i h=a*A i g := by
    by_contra hn
    push_neg at hn
    have hSub : colSpace A B≤K∙u := by
      unfold colSpace
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨d,rfl⟩
      obtain ⟨a,ha⟩ := hn d.val ((mem_activeSet A B d.val).mp d.property)
      exact Submodule.mem_span_singleton.mpr ⟨a,funext (fun i=>(ha i).symm)⟩
    have hh := Submodule.finrank_mono hSub
    rw [hRank,finrank_span_singleton hUne] at hh
    omega
  obtain ⟨h,hhAct,hh⟩ := hh
  let v : Vec := fun i=>A i h
  have hv := col_mem A B hhAct
  obtain ⟨s,hs⟩ : ∃ s,A 0 g*A s h-A s g*A 0 h≠0 := by
    by_contra hn
    push_neg at hn
    apply hh
    refine ⟨A 0 h/A 0 g,fun i=>?_⟩
    have he := sub_eq_zero.mp (hn i)
    field_simp [(mul_ne_zero_iff.mp hg.1).1]
    linear_combination he
  have hSpan := rank_two_vec_span (colSpace A B) hRank hu hv 0 s hs
  refine ⟨g,h,hg.active A B,hhAct,⟨⟨u,v,hu,hv,0,s,hs,hSpan,?_⟩,rfl,rfl⟩⟩
  intro i
  by_contra hn
  push_neg at hn
  obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 i
  obtain ⟨a,b,hspan⟩ := hSpan (fun k=>A k d) (col_mem A B (hd.active A B))
  have hg0 : A i g=0 := hn.1
  have hh0 : A i h=0 := hn.2
  exact (mul_ne_zero_iff.mp hd.1).1 (by rw [hspan]; simp [hg0,hh0])

namespace PlaneBasis
variable {U : Submodule K (Vec (K:=K))} (P : PlaneBasis U)

def Same (i j : Fin 4) : Prop := P.u i*P.v j=P.u j*P.v i

theorem zero_on_same {w : Vec (K:=K)} (hw : w∈U) {i j : Fin 4}
    (hSame : P.Same i j) (hi : w i=0) : w j=0 := by
  obtain ⟨a,b,hspan⟩ := P.span w hw
  unfold Same at hSame
  have hi' := hi
  rw [hspan i] at hi'
  rcases P.coord_nonzero i with hu|hv
  · apply mul_left_cancel₀ hu
    rw [mul_zero,hspan j]
    linear_combination P.u j*hi'+b*hSame
  · apply mul_left_cancel₀ hv
    rw [mul_zero,hspan j]
    linear_combination P.v j*hi'-a*hSame

theorem zero_same_iff {w : Vec (K:=K)} (hw : w∈U) (hwNe : w≠0)
    {i j : Fin 4} (hi : w i=0) : w j=0 ↔ P.Same i j := by
  constructor
  · intro hj
    by_contra hn
    unfold Same at hn
    obtain ⟨a,b,hspan⟩ := P.span w hw
    rw [hspan i] at hi
    rw [hspan j] at hj
    have ha : a=0 := by
      apply (mul_eq_zero.mp (show a*(P.u i*P.v j-P.u j*P.v i)=0 by
        linear_combination P.v j*hi-P.v i*hj)).resolve_right (sub_ne_zero.mpr hn)
    have hb : b=0 := by
      apply (mul_eq_zero.mp (show b*(P.u i*P.v j-P.u j*P.v i)=0 by
        linear_combination P.u i*hj-P.u j*hi)).resolve_right (sub_ne_zero.mpr hn)
    apply hwNe
    funext k
    simp [hspan,ha,hb]
  · intro hSame
    exact P.zero_on_same hw hSame hi

theorem same_symm {i j : Fin 4} : P.Same i j↔P.Same j i := by unfold Same; exact eq_comm

/-- No coordinate class of a 2-dimensional active factor plane contains
three rows. A centered witness on the fourth row must have a zero among
those three, and proportionality would force all three zeros (pure
active column). -/
theorem no_three_same [SafeCharFour K] (hMin : MinimumFailure A B)
    (hN1 : N1Frame A B) (P : PlaneBasis (colSpace A B))
    {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hij' : P.Same i j) (hik' : P.Same i k) : False := by
  obtain ⟨l,hil,hjl,hkl⟩ := PairData.exists_fourth i j k hij hik hjk
  have hall := four_exhaust hij hik.symm hjk.symm hil.symm hjl.symm hkl
  obtain ⟨d,hd⟩ := centered_exists A B hMin.1 hN1 l
  obtain ⟨r,hr⟩ := centered_col_no_dense A B hMin hd
  have hmem := col_mem A B (hd.active A B)
  have hdL := (mul_ne_zero_iff.mp hd.1).1
  have hi0 : A i d=0 := by
    rcases hall r with he|he|he|he
    · exact he ▸ hr
    · exact P.zero_on_same hmem (P.same_symm.mp hij') (he ▸ hr)
    · exact P.zero_on_same hmem (P.same_symm.mp hik') (he ▸ hr)
    · exact False.elim (hdL (he ▸ hr))
  have hj0 := P.zero_on_same hmem hij' hi0
  have hk0 := P.zero_on_same hmem hik' hi0
  obtain ⟨r,hr,hNZ⟩ := (minimum_no_pure_active A B hMin hdL (mul_ne_zero_iff.mp hd.1).2).1
  rcases hall r with he|he|he|he
  · exact hNZ (he.symm ▸ hi0)
  · exact hNZ (he.symm ▸ hj0)
  · exact hNZ (he.symm ▸ hk0)
  · exact hr he

end PlaneBasis
#print axioms col_no_basisVec
#print axioms exists_col_basis
#print axioms PlaneBasis.no_three_same
end
end SafeSerialFour.FinalRanks
