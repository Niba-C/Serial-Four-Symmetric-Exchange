import SerialFour.CharThreeActualClassificationFinal
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Mandatory

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem dot_span33 (w : Fin 4 → K) (g d : J) (a b : K)
    (hw : ∀ i, w i = a*A i g+b*A i d) (e : J) :
    B.mulVec w e = a*(B*A) e g+b*(B*A) e d := by
  change (∑ i, B e i * w i) = _
  simp_rw [hw]
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem R_independent_of_g {g q : J} {γ : K} (h : Shape A B g γ)
    (hA : ∀ d,∃ i,A i d≠0)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) :
    (¬ ∃ c : K,∀ i,A i q=c*A i g) ∧ (¬ ∃ c : K,∀ i,B q i=c*B g i) := by
  constructor
  · rintro ⟨c,hc⟩
    have ht := R_trace_zero A B h hSource hq
    have he : (B*A) q q=c*(B*A) q g := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc i]
      ring
    rw [ht,backward_cross A B h] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_right hq
    obtain ⟨i,hi⟩ := hA q
    exact hi (by rw [hc i,hz,zero_mul])
  · rintro ⟨c,hc⟩
    exact hq (by simp [IsR,X,hc,h.b0,h.b1,h.b2])

theorem R_ne_g {g q : J} {γ : K} (h : Shape A B g γ)
    (hq : IsR B q) : g≠q := by
  intro he
  apply hq
  simp [IsR,X,←he,h.b0,h.b1,h.b2]

/-- A near-tight cut in the original rank-four matrices suffices; no
new matroid-intersection axiom or singular-aggregate quotient is
required. The selected full g endpoint has exactly one R, on T. -/
structure RCut (g q : J) where
  S : Finset J
  T : Finset J
  f : Fin 4 ↪ J
  p : J
  cover : S∪T=Finset.univ
  overlap : S∩T={g,q}
  detA : (A.submatrix id f).det≠0
  detB : (B.submatrix f id).det≠0
  gf : g∈Set.range f
  qnf : q∉Set.range f
  rankA : 2≤(columnBlock A S).rank
  rankB : 2≤(rowBlock B T).rank
  rankSum : (columnBlock A S).rank+(rowBlock B T).rank=5
  satA : (cutIndices f S).card=(columnBlock A S).rank
  satB : (cutIndices f T).card=(rowBlock B T).rank
  pR : IsR B p
  pf : p∈Set.range f
  pT : p∈T
  onlyR : ∀ i,IsR B (f i)→f i=p

theorem RCut_exists [CharP K 3] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hAbs : IsEmpty (PairEndpoint A B g q))
    (hSingle : ∀ (f : Fin 4↪J), (A.submatrix id f).det≠0 →
      (B.submatrix f id).det≠0 → g∈Set.range f →
      ∀ i j,IsR B (f i)→IsR B (f j)→ f i=f j) : Nonempty (RCut A B g q) := by
  have hne := R_ne_g A B h hq
  have hInd := R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq
  have hNo (f : Fin 4↪J) (hg : g∈Set.range f) (hqf : q∈Set.range f) :
      ¬((A.submatrix id f).det≠0 ∧ (B.submatrix f id).det≠0) := by
    intro hf
    obtain ⟨E⟩ := pairEndpoint_of_range A B f hf.1 hf.2 hne hg hqf
    exact hAbs.false E
  obtain ⟨S,T,hcover,hinter,hra,hrb,hr⟩ :=
    minimum_absent_pair_near_tight A B hMin g q hInd.1 hInd.2 hNo
  obtain ⟨f,hfA,hfB,hgf⟩ := minimum_bilateral_usable A B hMin g
  have hqf : q∉Set.range f := fun he => hNo f hgf he ⟨hfA,hfB⟩
  obtain ⟨hSatA,hSatB⟩ := overlap_cut_saturation A B f hfA hfB hgf hqf S T hcover hinter hr
  obtain ⟨i,hi⟩ := full_basis_R_exists A B h f hfB
  let p := f i
  have hU (j : Fin 4) (hj : IsR B (f j)) : f j=p := hSingle f hfA hfB hgf j i hj hi
  have hpT : p∈T := by
    by_contra hn
    have ht : ∀ j,f j∈T → dotTest (fun k=>A k g) (fun k=>B (f j) k)=0 := by
      intro j hj
      change (B*A) (f j) g=0
      rw [backward_cross A B h]
      by_contra hh
      exact hn (hU j hh ▸ hj)
    have hqT : q∈T := by
      have hh : q∈S∩T := by rw [hinter]; simp
      exact (Finset.mem_inter.mp hh).2
    have he := saturated_row_test B f hfB T hSatB (dotTest (fun k=>A k g)) ht q hqT
    change (B*A) q g=0 at he
    exact hq ((backward_cross A B h q).symm.trans he)
  exact ⟨⟨S,T,f,p,hcover,hinter,hfA,hfB,hgf,hqf,hra,hrb,hr,hSatA,hSatB,hi,⟨i,rfl⟩,hpT,hU⟩⟩

namespace RCut
variable {g q : J} (C : RCut A B g q)
theorem gS : g∈C.S := by
  have hh : g∈C.S∩C.T := by rw [C.overlap]; simp
  exact (Finset.mem_inter.mp hh).1
theorem gT : g∈C.T := by
  have hh : g∈C.S∩C.T := by rw [C.overlap]; simp
  exact (Finset.mem_inter.mp hh).2
theorem qS : q∈C.S := by
  have hh : q∈C.S∩C.T := by rw [C.overlap]; simp
  exact (Finset.mem_inter.mp hh).1
theorem qT : q∈C.T := by
  have hh : q∈C.S∩C.T := by rw [C.overlap]; simp
  exact (Finset.mem_inter.mp hh).2

theorem p_not_S {γ : K} (h : Shape A B g γ) : C.p∉C.S := by
  intro hp
  have he : C.p∈C.S∩C.T := Finset.mem_inter.mpr ⟨hp,C.pT⟩
  rw [C.overlap,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with he|he
  · exact R_ne_g A B h C.pR he.symm
  · obtain ⟨i,hi⟩ := C.pf
    exact C.qnf ⟨i,hi.trans he⟩

theorem p_not_span {γ : K} (h : Shape A B g γ) :
    ¬ ∃ a b : K,∀ i,A i C.p=a*A i g+b*A i q := by
  obtain ⟨r,hr⟩ := C.pf
  let M := A.submatrix id C.f
  let L := M⁻¹
  have hInv : L*M=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr C.detA)
  let F := dotTest (fun k=>L r k)
  have hTest : ∀ i, C.f i∈C.S → F (fun k=>A k (C.f i))=0 := by
    intro i hi
    have hne : r≠i := by intro he; exact C.p_not_S A B h (hr ▸ (he.symm ▸ hi))
    have hh := congrArg (fun N : Matrix (Fin 4) (Fin 4) K=>N r i) hInv
    change (∑ k : Fin 4,L r k*A k (C.f i))=(1:Matrix (Fin 4) (Fin 4) K) r i at hh
    change (∑ k : Fin 4,A k (C.f i)*L r k)=0
    calc
      _ = ∑ k : Fin 4,L r k*A k (C.f i) := by apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by rw [hh,Matrix.one_apply,if_neg hne]
  have hSat : (cutIndices C.f C.S).card=(rowBlock A.transpose C.S).rank := by
    change (cutIndices C.f C.S).card=(columnBlock A C.S).transpose.rank
    rw [Matrix.rank_transpose]
    exact C.satA
  have hDet : (A.transpose.submatrix C.f id).det≠0 := by
    change ((A.submatrix id C.f).transpose).det≠0
    rw [Matrix.det_transpose]
    exact C.detA
  have hZero := saturated_row_test A.transpose C.f hDet C.S hSat F hTest
  rintro ⟨a,b,hab⟩
  have hP : F (fun k=>A k C.p)=1 := by
    have hh := congrArg (fun N : Matrix (Fin 4) (Fin 4) K=>N r r) hInv
    change (∑ k : Fin 4,L r k*A k (C.f r))=(1:Matrix (Fin 4) (Fin 4) K) r r at hh
    simpa [F,dotTest,hr,mul_comm,Matrix.one_apply] using hh
  have hv : (fun k=>A k C.p) = a • (fun k=>A k g)+b • (fun k=>A k q) := by
    funext i
    exact hab i
  have hg0 := hZero g (C.gS A B)
  have hq0 := hZero q (C.qS A B)
  change F (fun k=>A k g)=0 at hg0
  change F (fun k=>A k q)=0 at hq0
  rw [hv,map_add,map_smul,map_smul,hg0,hq0] at hP
  simp at hP

theorem lowA_span {γ : K} (h : Shape A B g γ)
    (hInd : ¬∃ c : K,∀ i,A i q=c*A i g)
    (hRank : (columnBlock A C.S).rank=2) :
    ∀ d∈C.S, ∃ a b : K,∀ i,A i d=a*A i g+b*A i q := by
  have hm : ∃ j : Fin 4, A 0 g*A j q-A 0 q*A j g≠0 := by
    by_contra hn
    push_neg at hn
    apply hInd
    refine ⟨A 0 q,?_⟩
    intro i
    have hh := hn i
    rw [h.a0,one_mul] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨j,hj⟩ := hm
  let gS : ↥C.S := ⟨g,C.gS A B⟩
  let qS : ↥C.S := ⟨q,C.qS A B⟩
  have hminor : ((columnBlock A C.S).submatrix (![0,j] : Fin 2→Fin 4) ![gS,qS]).det≠0 := by
    rw [Matrix.det_fin_two]
    exact hj
  intro d hd
  have hmem : (fun i=>A i d) ∈ LinearMap.range (columnBlock A C.S).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨⟨d,hd⟩,rfl⟩
  exact rank_two_range_span (columnBlock A C.S) hRank 0 j gS qS hminor hmem

theorem lowA_annihilator {γ : K} (h : Shape A B g γ)
    (hMin : MinimumFailure A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hRank : (columnBlock A C.S).rank=2) :
    ∀ e,(B*A) e q≠0 → e∈C.S := by
  have hB : (rowBlock B C.T).rank=3 := by have hh:=C.rankSum; omega
  obtain ⟨w,hw,hker⟩ := rank_three_kernel (rowBlock B C.T) hB
  have hmem := cover_kernel_range A B hMin.1 C.S C.T C.cover w hker
  have hInd := (R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq).1
  obtain ⟨j,hj⟩ : ∃ j : Fin 4,A 0 g*A j q-A 0 q*A j g≠0 := by
    by_contra hn
    push_neg at hn
    apply hInd
    refine ⟨A 0 q,fun i=>?_⟩
    have hh := hn i
    rw [h.a0,one_mul] at hh
    exact sub_eq_zero.mp hh
  let gS : ↥C.S := ⟨g,C.gS A B⟩
  let qS : ↥C.S := ⟨q,C.qS A B⟩
  have hminor : ((columnBlock A C.S).submatrix (![0,j] : Fin 2→Fin 4) ![gS,qS]).det≠0 := by
    rw [Matrix.det_fin_two]
    exact hj
  obtain ⟨a,b,hwSpan⟩ := rank_two_range_span (columnBlock A C.S) hRank 0 j gS qS hminor hmem
  have hs (i : Fin 4) : w i=a*A i g+b*A i q := hwSpan i
  have hQ := congrFun hker ⟨q,C.qT A B⟩
  change B.mulVec w q=0 at hQ
  rw [dot_span33 A B w g q a b hs q,backward_cross A B h,
    R_trace_zero A B h hSource hq,mul_zero,add_zero] at hQ
  have ha := (mul_eq_zero.mp hQ).resolve_right hq
  have hb : b≠0 := by intro he; apply hw; funext i; simp [hs,ha,he]
  intro e he
  by_contra hn
  have ht : e∈C.T := by
    have hh : e∈C.S∪C.T := by rw [C.cover]; simp
    exact (Finset.mem_union.mp hh).resolve_left hn
  have hh := congrFun hker ⟨e,ht⟩
  change B.mulVec w e=0 at hh
  rw [dot_span33 A B w g q a b hs e,ha,zero_mul,zero_add] at hh
  exact mul_ne_zero hb he hh

end RCut
end
end SerialFour.Source33
