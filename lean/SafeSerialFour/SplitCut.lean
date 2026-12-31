import SafeSerialFour.SafeCharFour
import SafeSerialFour.SplitFrame
open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem reconstruct_phi_witness [SafeCharFour K] (hMin : MinimumFailure A B)
    (phi : Fin 4→K) {i : Fin 4} (hi : phi i≠0) :
    ∃ d,evalRow A.transpose d phi≠0∧B d i≠0 := by
  by_contra hn
  push_neg at hn
  have hAB : B.transpose*A.transpose=1 := by rw [←Matrix.transpose_mul,hMin.1,Matrix.transpose_one]
  have he := congrFun (identity_reconstruct B.transpose A.transpose hAB phi) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply] at he
  have hz : (∑d:J,evalRow A.transpose d phi*B d i)=0 := by
    apply Fintype.sum_eq_zero
    intro d
    by_cases h : evalRow A.transpose d phi=0
    · simp [h]
    · simp [hn d h]
  exact hi (he.trans hz)

namespace SplitFrame
variable {P : NormalizedPlane A B} {r s k l : Fin 4} {a b : K}
variable (S : SplitFrame P r s k l a b)
include S
variable {g h : J} (G : SplitArc A B r s k l a b g) (H : SplitArc A B s r l k b a h)
include G H

theorem independent :
    (¬∃ c : K,∀i,A i h=c*A i g)∧(¬∃ c : K,∀i,B h i=c*B g i) := by
  constructor
  · rintro ⟨c,hc⟩
    have he := hc k
    rw [G.Ak,H.Al,mul_zero] at he
    exact mul_ne_zero (sub_ne_zero.mpr S.ab) H.scale_ne he
  · rintro ⟨c,hc⟩
    exact H.Br (by rw [hc s,G.Bs,mul_zero])

theorem absent [SafeCharFour K] (hMin : MinimumFailure A B) : ¬PairViable A B g h := by
  intro hv
  have hne : g≠h := by
    intro he
    exact mul_ne_zero (sub_ne_zero.mpr S.ab) H.scale_ne
      (by rw [←H.Al,←he,G.Ak])
  obtain ⟨E⟩ := pairEndpoint_of_viable hne hv
  have hR1 : (framePair A B g h).Reach r l := by
    refine ⟨?_,Or.inl (Or.inl (G.factor_active S.an))⟩
    change (A r g*A l h-A r h*A l g)*(B g r*B h l-B g l*B h r)≠0
    rw [H.Ak,H.As,G.Al,H.Bk,G.Bl,mul_zero,zero_sub,zero_mul,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr S.bn) H.scale_ne)
      (mul_ne_zero (sub_ne_zero.mpr (Ne.symm S.ab)) G.scale_ne)))
      (mul_ne_zero G.Br (neg_ne_zero.mpr H.Br))
  have hR2 : (framePair A B g h).Reach s k := by
    refine ⟨?_,Or.inl (Or.inr (H.factor_active S.bn))⟩
    change (A s g*A k h-A s h*A k g)*(B g s*B h k-B g k*B h s)≠0
    rw [G.As,H.Al,G.Ak,G.Bs,G.Bk,mul_zero,sub_zero,zero_mul,zero_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne)
      (mul_ne_zero (sub_ne_zero.mpr S.ab) H.scale_ne))
      (neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr G.Br) H.Br))
  exact Source33.no_disjoint_reach A B E (minimum_noFlag A B hMin)
    S.hsk.symm S.hrk.symm S.hkl S.hrs.symm S.hsl S.hrl G.Ak
    (by rw [G.As]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne)
    (by rw [G.Ar]; exact mul_ne_zero (neg_ne_zero.mpr S.an) G.scale_ne)
    (by rw [G.Al]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm S.ab)) G.scale_ne)
    (PairData.reach_symm.mp hR2) hR1

def phi (_S : SplitFrame P r s k l a b) : Fin 4→K :=
  fun i=>if i=r then b else if i=s then -a else if i=k then -b else a

omit G H in theorem phi_r : S.phi r=b := by simp [phi]
omit G H in theorem phi_s : S.phi s= -a := by simp [phi,Ne.symm S.hrs]
omit G H in theorem phi_k : S.phi k= -b := by simp [phi,Ne.symm S.hrk,Ne.symm S.hsk]
omit G H in theorem phi_l : S.phi l=a := by simp [phi,Ne.symm S.hrl,Ne.symm S.hsl,Ne.symm S.hkl]

theorem phi_mem : S.phi∈pairPlane (fun t=>B g t) (fun t=>B h t) := by
  apply (pairPlane_mem_iff _ _ _).mpr
  refine ⟨b/B g r,-a/B h s,fun i=>?_⟩
  rcases four_exhaust S.hrs (Ne.symm S.hrk) (Ne.symm S.hsk) (Ne.symm S.hrl) (Ne.symm S.hsl) S.hkl i with he|he|he|he
  · rw [he,S.phi_r,H.Bs,mul_zero,add_zero,div_mul_cancel₀ _ G.Br]
  · rw [he,S.phi_s,G.Bs,mul_zero,zero_add,div_mul_cancel₀ _ H.Br]
  · rw [he,S.phi_k,G.Bk,H.Bl,mul_zero,add_zero]; field_simp [G.Br] <;> ring
  · rw [he,S.phi_l,G.Bl,H.Bk,mul_zero,zero_add]; field_simp [H.Br] <;> ring

structure LeftAtom (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (r s k l : Fin 4) (d : J) : Prop where
  Ar : A r d=0
  As : A s d=0
  Ak : A k d=0
  Al : A l d≠0
  Br : B d r≠0
  Bs : B d s=0
  Bk : B d k= -B d r
  Bl : B d l=0

theorem pure_contributor [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B)
    {d : J} (hd : evalRow A.transpose d S.phi≠0) (hdr : B d r≠0) :
    LeftAtom A B r s k l d := by
  obtain ⟨hIndA,hIndB⟩ := S.independent G H
  have hPhiNe : S.phi≠0 := fun he=>S.bn (S.phi_r.symm.trans (congrFun he r))
  have hSum : ∑i,S.phi i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,
    S.phi_r,S.phi_s,S.phi_k,S.phi_l]; ring
  have hZ : ∑i,S.phi i*P.z i=0 := by rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,
    S.phi_r,S.phi_s,S.phi_k,S.phi_l,S.zr,S.zs,S.zk,S.zl]; ring
  obtain ⟨hW,hIn,hN⟩ := P.lowB hMin hTriple (G.active S.an) (H.active S.bn) hIndA hIndB
    (S.absent G H hMin) S.phi hPhiNe (S.phi_mem G H) hSum hZ d hd
  obtain ⟨x,y,he⟩ := (pairPlane_mem_iff _ _ _).mp hW
  have hBk : B d k= -B d r := by
    rw [he k,he r,G.Bk,H.Bl,H.Bs]
    ring
  have hBl : B d l= -B d s := by
    rw [he l,he s,G.Bl,G.Bs,H.Bk]
    ring
  have hAr := (mul_eq_zero.mp (no_active_prod A B hIn r)).resolve_right hdr
  have hAk := (mul_eq_zero.mp (no_active_prod A B hIn k)).resolve_right (by rw [hBk]; exact neg_ne_zero.mpr hdr)
  have hBs : B d s=0 := by
    by_contra hn
    have hAs := (mul_eq_zero.mp (no_active_prod A B hIn s)).resolve_right hn
    have hAl := (mul_eq_zero.mp (no_active_prod A B hIn l)).resolve_right (by rw [hBl]; exact neg_ne_zero.mpr hn)
    obtain ⟨i,hi⟩ := (minimum_bilateral A B hMin).1 d
    rcases four_exhaust S.hrs (Ne.symm S.hrk) (Ne.symm S.hsk) (Ne.symm S.hrl) (Ne.symm S.hsl) S.hkl i with he|he|he|he
    · exact hi (he.symm ▸ hAr)
    · exact hi (he.symm ▸ hAs)
    · exact hi (he.symm ▸ hAk)
    · exact hi (he.symm ▸ hAl)
  rw [hBs,neg_zero] at hBl
  have hBsSum : ∑i,B d i=0 := by
    rw [sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl,hBs,hBl,hBk]
    ring
  have hAs : A s d=0 := by
    by_contra hn
    have hhd := inactive_sumzero_cross_zero hMin hIn hBsSum (H.factor_active S.bn) hn (hN h (H.active S.bn))
    rw [H.cross_row (Ne.symm S.hrs) S.hsl S.hsk S.hrl S.hrk (Ne.symm S.hkl)] at hhd
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hhd).resolve_left H.Br)
    apply hd
    rw [evalRow,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl]
    simp [Matrix.transpose_apply,hAr,hAk,S.phi_r,S.phi_s,S.phi_k,S.phi_l,he] <;> ring
  have hAl : A l d≠0 := by
    intro hn
    apply hd
    rw [evalRow,sum_four_distinct _ S.hrs S.hrk S.hrl S.hsk S.hsl S.hkl]
    simp [Matrix.transpose_apply,hAr,hAk,hAs,hn]
  exact ⟨hAr,hAs,hAk,hAl,hdr,hBs,hBk,hBl⟩

theorem exists_left_atom [SafeCharFour K] (hMin : MinimumFailure A B) (hTriple : AllActiveTripleZero A B) :
    ∃d,LeftAtom A B r s k l d := by
  obtain ⟨d,hd,hBr⟩ := reconstruct_phi_witness hMin S.phi (by rw [S.phi_r]; exact S.bn)
  exact ⟨d,S.pure_contributor G H hMin hTriple hd hBr⟩

end SplitFrame
end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.SplitFrame.exists_left_atom
