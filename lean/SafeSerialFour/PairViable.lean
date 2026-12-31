import SafeSerialFour.SafeCharFour
import SafeSerialFour.LocalEndpoint

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def PairViable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (g h : J) : Prop :=
  ∃ f : Fin 4 ↪ J, (A.submatrix id f).det≠0∧(B.submatrix f id).det≠0∧
    g∈Set.range f∧h∈Set.range f

theorem pairEndpoint_of_viable [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J}
    (hne : g≠h) (hv : PairViable A B g h) : Nonempty (PairEndpoint A B g h) := by
  obtain ⟨f,hA,hB,⟨i,hi⟩,⟨j,hj⟩⟩ := hv
  have hij : i≠j := fun hh=>hne (hi.symm.trans ((congrArg f hh).trans hj))
  obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ := PairData.exists_complement_pair i j hij
  obtain ⟨e,he0,he1,he2,he3⟩ := PairData.exists_perm_four i j k l hij hik hil hjk hjl hkl
  let d := e.toEmbedding.trans f
  have hA' : (A.submatrix id d).det≠0 := (col_perm_det_ne_zero _ e).mpr hA
  have hB' : (B.submatrix d id).det≠0 := (row_perm_det_ne_zero _ e).mpr hB
  refine ⟨⟨d,?_,?_,hA',hB'⟩⟩
  · change f (e 0) = g; rw [he0,hi]
  · change f (e 1) = h; rw [he1,hj]

namespace PairEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J}
variable (E : PairEndpoint A B g h)
include E

theorem column_not_proportional :
    ¬∃ c : K,∀ i,A i h=c*A i g := by
  rintro ⟨c,hc⟩
  apply E.detA
  apply det_zero_of_proportional (A.submatrix id E.f) (g:=0) (h:=1) (by decide) c
  intro i
  change A i (E.f 1)=c*A i (E.f 0)
  rw [E.first,E.second,hc]

theorem row_not_proportional :
    ¬∃ c : K,∀ i,B h i=c*B g i := by
  rintro ⟨c,hc⟩
  have hh : (B.submatrix E.f id).transpose.det=0 := by
    apply det_zero_of_proportional (B.submatrix E.f id).transpose (g:=0) (h:=1) (by decide) c
    intro i
    change B (E.f 1) i=c*B (E.f 0) i
    rw [E.first,E.second,hc]
  rw [Matrix.det_transpose] at hh
  exact E.detB hh

theorem reach_off_pair [SafeCharFour K] (hNo : ¬SerialFlag A B)
    (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hR : (framePair A B g h).Reach i j) :
    (Off01 E.U E.V k∧Off10 E.U E.V l)∨(Off10 E.U E.V k∧Off01 E.U E.V l) :=
  forbidden_pair_opposite E.normalized
    (E.reached_external_forbidden hNo hR (Ne.symm hik) (Ne.symm hjk))
    (E.reached_external_forbidden hNo hR (Ne.symm hil) (Ne.symm hjl))
    ((E.complementary_tests i j k l hij hik hil hjk hjl hkl).mp hR.1)

theorem triangular_of_reach [SafeCharFour K] (hAB : A*B=1) (hNo : ¬SerialFlag A B)
    {i j : Fin 4} (hr : (framePair A B g h).Reach i j) :
    (E.U*E.V) 0 1=0∨(E.U*E.V) 1 0=0 := by
  have hij := PairData.reach_ne hr
  obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ := PairData.exists_complement_pair i j hij
  have hk := E.reached_external_forbidden hNo hr (Ne.symm hik) (Ne.symm hjk)
  have hl := E.reached_external_forbidden hNo hr (Ne.symm hil) (Ne.symm hjl)
  rw [←E.atom_sum hAB]
  rcases E.reach_off_pair hNo i j k l hij hik hil hjk hjl hkl hr with h | h
  · exact triangular_of_forbidden_opposite E.normalized hk hl h.1 h.2
  · exact triangular_of_forbidden_opposite E.normalized hl hk h.2 h.1

end PairEndpoint
end
end SafeSerialFour

#print axioms SafeSerialFour.pairEndpoint_of_viable
#print axioms SafeSerialFour.PairEndpoint.triangular_of_reach
