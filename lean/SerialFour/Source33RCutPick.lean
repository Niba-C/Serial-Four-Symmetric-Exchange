import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33RCut

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem full_col_no_parallel (f : Fin 4↪J) (hA : (A.submatrix id f).det≠0)
    {g d : J} (hgf : g∈Set.range f) (hdf : d∈Set.range f) (hne : g≠d) :
    ¬∃ c : K,∀ i,A i d=c*A i g := by
  obtain ⟨r,hr⟩ := hgf
  obtain ⟨s,hs⟩ := hdf
  have hsr : s≠r := by intro he; exact hne (hr.symm.trans (he ▸ hs))
  let M := A.submatrix id f
  let L := M⁻¹
  have hInv : L*M=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
  have h0 := congrArg (fun N : Matrix (Fin 4) (Fin 4) K=>N s r) hInv
  have h1 := congrArg (fun N : Matrix (Fin 4) (Fin 4) K=>N s s) hInv
  change (∑ k : Fin 4,L s k*A k (f r))=(1:Matrix (Fin 4) (Fin 4) K) s r at h0
  change (∑ k : Fin 4,L s k*A k (f s))=(1:Matrix (Fin 4) (Fin 4) K) s s at h1
  rw [hr,Matrix.one_apply,if_neg hsr] at h0
  rw [hs,Matrix.one_apply,if_pos rfl] at h1
  rintro ⟨c,hc⟩
  simp_rw [hc,mul_left_comm (L s _) c] at h1
  rw [←Finset.mul_sum,h0,mul_zero] at h1
  exact one_ne_zero h1.symm

namespace RCut
variable {g q : J} (C : RCut A B g q)

theorem lowB_span {γ : K} (h : Shape A B g γ)
    (hRank : (rowBlock B C.T).rank=2) :
    ∃ a b : K,∀ i,B q i=a*B g i+b*B C.p i := by
  have hm : ∃ j : Fin 4, B g 0*B C.p j-B C.p 0*B g j≠0 := by
    by_contra hn
    push_neg at hn
    have hx : X B g=0 := by simp [X,h.b0,h.b1,h.b2]
    have hp : γ*X B C.p=B C.p 0*X B g := by
      have h0 := sub_eq_zero.mp (hn 0)
      have h1 := sub_eq_zero.mp (hn 1)
      have h2 := sub_eq_zero.mp (hn 2)
      rw [h.b0] at h0 h1 h2
      unfold X
      rw [h.b0]
      linear_combination h0+h1+h2
    rw [hx,mul_zero] at hp
    exact mul_ne_zero h.gamma_ne C.pR hp
  obtain ⟨j,hj⟩ := hm
  let M := (rowBlock B C.T).transpose
  let gT : ↥C.T := ⟨g,C.gT A B⟩
  let pT : ↥C.T := ⟨C.p,C.pT⟩
  have hM : M.rank=2 := by rw [show M=(rowBlock B C.T).transpose from rfl,Matrix.rank_transpose,hRank]
  have hminor : (M.submatrix (![0,j] : Fin 2→Fin 4) ![gT,pT]).det≠0 := by
    rw [Matrix.det_fin_two]
    exact hj
  have hmem : (fun i=>B q i)∈LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨⟨q,C.qT A B⟩,rfl⟩
  exact rank_two_range_span M hM 0 j gT pT hminor hmem

/-- A low-A-rank cut supplies a second selected label d on its column
side, with a nonzero coefficient of q in the two-column span. -/
theorem lowA_pick [CharP K 3] {γ : K} (h : Shape A B g γ)
    (hMin : MinimumFailure A B)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hRank : (columnBlock A C.S).rank=2) :
    ∃ d : J, ∃ a b : K, b≠0 ∧ d∈C.S ∧ d∈Set.range C.f ∧ d≠g ∧
      d≠C.p ∧ IsNeutral A B d ∧ (∀ i,A i d=a*A i g+b*A i q) ∧
      Nonempty (PairEndpoint A B g d) := by
  obtain ⟨r,hr⟩ := C.gf
  have hrS : r∈cutIndices C.f C.S := (mem_cutIndices C.f C.S r).mpr (hr.symm ▸ C.gS A B)
  have hcard : (cutIndices C.f C.S).card=2 := C.satA.trans hRank
  obtain ⟨i,hiS,hine⟩ : ∃ i∈cutIndices C.f C.S,i≠r := by
    by_contra hn
    push_neg at hn
    have he : cutIndices C.f C.S ⊆ {r} := by
      intro j hj
      simp [hn j hj]
    have hh := Finset.card_le_card he
    rw [hcard,Finset.card_singleton] at hh
    omega
  let d := C.f i
  have hdS : d∈C.S := (mem_cutIndices C.f C.S i).mp hiS
  have hdF : d∈Set.range C.f := ⟨i,rfl⟩
  have hdg : d≠g := fun he=>hine (C.f.injective (he.trans hr.symm))
  have hdp : d≠C.p := fun he=>C.p_not_S A B h (he ▸ hdS)
  have hdX : X B d=0 := by by_contra hn; exact hdp (C.onlyR i hn)
  have hInd := (R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq).1
  obtain ⟨a,b,hspan⟩ := C.lowA_span A B h hInd hRank d hdS
  have hb : b≠0 := by
    intro he
    apply full_col_no_parallel A C.f C.detA C.gf hdF hdg.symm
    exact ⟨a,fun i=>by simp [hspan,he]⟩
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hqy := (L_R_disjoint A B h hgPair q).resolve_right hq
  have hdy : y A d=0 := by
    unfold y
    rw [hspan 0,hspan 1,hspan 3,h.a0,h.a1,h.a3]
    unfold y at hqy
    linear_combination b*hqy
  exact ⟨d,a,b,hb,hdS,hdF,hdg,hdp,⟨hdy,hdX⟩,hspan,
    pairEndpoint_of_range A B C.f C.detA C.detB hdg.symm C.gf hdF⟩

end RCut
end
end SerialFour.Source33
