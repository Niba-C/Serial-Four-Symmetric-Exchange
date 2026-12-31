import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Mirror

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem typeK_unique (hMin : MinimumFailure A B) {p d : J}
    (hp : TypeK A B p) (hd : TypeK A B d) : d=p := by
  let c := (A 0 d*B d 2)/(A 0 p*B p 2)
  apply minimum_proportional_eq A B hMin c
  ext i j
  change A i d*B d j=c*(A i p*B p j)
  fin_cases i <;> fin_cases j <;>
    simp [hp.a1,hp.a2,hp.a3,hp.b0,hp.b1,hp.b3,hd.a1,hd.a2,hd.a3,hd.b0,hd.b1,hd.b3,c] <;>
    field_simp [hp.a0,hp.b2] <;> ring

theorem typeK_no_pureR [CharP K 3] {g : J} {γ : K} (h : Shape A B g γ)
    (hMin : MinimumFailure A B) (hProp : KindKProperties A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    {q : J} (hq : IsR B q) (ha0 : A 0 q=0) (ha1 : A 1 q=0) : False := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  obtain ⟨ha2,ha3,hb2⟩ := viable_R_pure_if_offS A B h hgPair hSource
    (minimum_bilateral A B hMin).1 hq ha0 ha1
  have hy := (L_R_disjoint A B h hgPair q).resolve_right hq
  have hu : u A q≠0 := by simpa [u,ha1] using ha2
  have hb : X B q-W B q≠0 := by simpa [W,hb2,IsR] using hq
  rcases hProp.pureA q ⟨Or.inl (neg_ne_zero.mpr hu),Or.inr hb⟩ with hh|hh
  · exact hu hh
  · exact neg_ne_zero.mpr hu (by simpa [hy] using hh)

theorem typeK_only_viable_R [CharP K 3] (hMin : MinimumFailure A B)
    {g p q : J} {γ : K} (h : Shape A B g γ) (hp : TypeK A B p)
    (hProp : KindKProperties A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (E : PairEndpoint A B g q) : q=p := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  by_cases ha0 : A 0 q=0
  · by_cases ha1 : A 1 q=0
    · exact False.elim (typeK_no_pureR A B h hMin hProp hSource hq ha0 ha1)
    · let A' := mirrorA A
      let B' := mirrorB B
      have hMin' := mirror_min A B hMin
      have hShape' := mirror_shape A B h
      have hPair' : ∀ d,pairTerm (B'*A') g d=0 := by intro d; rw [show B'*A'=B*A from mirror_gram A B]; exact hgPair d
      have hq' : IsR B' q := by simpa [IsR,B'] using hq
      have ha0' : A' 0 q≠0 := by simpa [A'] using ha1
      have E' := mirrorEndpoint A B E
      rcases viable_R_first A' B' hShape' E' (minimum_noFlag A' B' hMin') hPair'
          (mirror_source A B hSource) hq' ha0' with hS|hK
      · exact False.elim (typeS_not_viable A' B' hMin' hShape' hS (mirror_source A B hSource) E')
      · have hMirror := typeK_properties A' B' hShape' hK hMin'.1 (minimum_noFlag A' B' hMin') E'
        exact False.elim (two_typeK_contradiction A B hMin h hp hProp hMirror)
  · rcases viable_R_first A B h E (minimum_noFlag A B hMin) hgPair hSource hq ha0 with hS|hK
    · exact False.elim (typeS_not_viable A B hMin h hS hSource E)
    · exact typeK_unique A B hMin hp hK

/-- A full actual donor basis always contains a label from R, since
its B rows cannot all annihilate the nonzero column of g. -/
theorem full_basis_R_exists {g : J} {γ : K} (h : Shape A B g γ)
    (f : Fin 4 ↪ J) (hB : (B.submatrix f id).det≠0) : ∃ i, IsR B (f i) := by
  by_contra hn
  push_neg at hn
  let C := B.submatrix f id
  let w : Fin 4→K := fun i=>A i g
  have hz : C.mulVec w=0 := by
    funext i
    change (B*A) (f i) g=0
    rw [backward_cross A B h]
    exact not_ne_iff.mp (hn i)
  have he : C⁻¹*C=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
  have hw : w=0 := by
    calc
      _ = (1 : Matrix (Fin 4) (Fin 4) K).mulVec w := by simp
      _ = C⁻¹.mulVec (C.mulVec w) := by rw [Matrix.mulVec_mulVec,he]
      _ = 0 := by rw [hz,Matrix.mulVec_zero]
  exact one_ne_zero (h.a0.symm.trans (congrFun hw 0))

theorem typeK_mandatory [CharP K 3] (hMin : MinimumFailure A B)
    {g p : J} {γ : K} (h : Shape A B g γ) (hp : TypeK A B p)
    (hProp : KindKProperties A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (f : Fin 4 ↪ J) (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (hg : g∈Set.range f) :
    p∈Set.range f ∧ ∀ i,IsR B (f i)→f i=p := by
  have hgR : ¬IsR B g := by simp [IsR,X,h.b0,h.b1,h.b2]
  have hh (i : Fin 4) (hi : IsR B (f i)) : f i=p := by
    have hne : g≠f i := by intro he; exact hgR (he.symm ▸ hi)
    obtain ⟨E⟩ := pairEndpoint_of_range A B f hA hB hne hg ⟨i,rfl⟩
    exact typeK_only_viable_R A B hMin h hp hProp hSource hi E
  obtain ⟨i,hi⟩ := full_basis_R_exists A B h f hB
  exact ⟨⟨i,hh i hi⟩,hh⟩

#print axioms typeK_only_viable_R
#print axioms full_basis_R_exists
#print axioms typeK_mandatory

end SerialFour.Source33
