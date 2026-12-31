import SafeSerialFour.SafeCharFour
import SafeSerialFour.DistinctRetain

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem N_two_active_B_two_zeros_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g : J} (ht : (B*A) g g≠0) {r s i j : Fin 4} (hrs : r≠s) (hij : i≠j)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0)
    (hi : B g i=0) (hj : B g j=0) : False := by
  apply N_two_active_A_two_zeros_impossible B.transpose A.transpose (minimum_transpose A B hMin)
    (g:=g) (r:=r) (s:=s) (i:=i) (j:=j) (by rw [←Matrix.transpose_mul]; exact ht) hrs hij
  · simpa [Matrix.transpose_apply,mul_comm] using hr
  · simpa [Matrix.transpose_apply,mul_comm] using hs
  · exact hi
  · exact hj

theorem pairedFull_swap_first_two [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hFull : PairedFull A B g h p q) : PairedFull A B h g p q := by
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four 1 0 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [e0,e1,e2,e3] using pairedFull_permute_labels hFull e

theorem pairedFull_transpose {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h p q : J} (hFull : PairedFull A B g h p q) :
    PairedFull B.transpose A.transpose g h p q := by
  constructor
  · change (B.submatrix ![g,h,p,q] id).transpose.det≠0
    rw [Matrix.det_transpose]; exact hFull.2
  · change (A.submatrix id ![g,h,p,q]).transpose.det≠0
    rw [Matrix.det_transpose]; exact hFull.1

theorem pairedTriple_transpose {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {r s k : Fin 4} {g h d : J} (hTriple : PairedTriple A B r s k g h d) :
    PairedTriple B.transpose A.transpose r s k g h d := by
  constructor
  · change (B.submatrix ![g,h,d] ![r,s,k]).transpose.det≠0
    rw [Matrix.det_transpose]; exact hTriple.2
  · change (A.submatrix ![r,s,k] ![g,h,d]).transpose.det≠0
    rw [Matrix.det_transpose]; exact hTriple.1

namespace DistinctRetainShape
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {r s k l : Fin 4} {g h d q : J}
variable (S : DistinctRetainShape A B r s k l g h d)
include S

theorem impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hFull : PairedFull A B g h d q) (htd : (B*A) d d≠0) : False := by
  have hs (v : Fin 4→K) := sum_four_distinct v hrs hrk hrl hsk hsl hkl
  have Agl : A l g=0 := by
    obtain ⟨i,hi⟩ := (minimum_no_dense_any A B hMin g).1
    rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
    · exact False.elim (S.Agr (he ▸ hi))
    · exact False.elim (S.Ags (he ▸ hi))
    · exact False.elim (S.Agk (he ▸ hi))
    · exact he ▸ hi
  have htdh : (B*A) h h=0 := by
    by_contra ht
    have Ahl : A l h=0 := by
      by_contra H
      exact N_two_active_B_two_zeros_impossible A B hMin ht hsl hrk
        (mul_ne_zero S.Ahs S.Bhs) (mul_ne_zero H S.Bhl) S.Bhr S.Bhk
    have he : (B*A) d h=0 := by
      rw [Matrix.mul_apply,hs,S.Bdr,S.Bds,S.Ahk,Ahl]
      ring
    have hT := minimum_trace_pair_zero A B hMin d h htd ht
    unfold pairTerm at hT
    rw [he,zero_mul,sub_zero] at hT
    exact mul_ne_zero htd ht hT
  have hdh : (B*A) d h≠0 := by
    have hAhl : A l h≠0 := by
      intro hz
      apply mul_ne_zero S.Ahs S.Bhs
      rw [Matrix.mul_apply,hs,S.Bhr,S.Bhk,hz] at htdh
      linear_combination htdh
    rw [Matrix.mul_apply,hs,S.Bdr,S.Bds,S.Ahk]
    simpa using mul_ne_zero S.Bdl hAhl
  have hhd : (B*A) h d=0 := by
    have hT := minimum_zero_trace_active_all_pair_zero A B hMin h htdh
      ⟨s,mul_ne_zero S.Ahs S.Bhs⟩ d
    unfold pairTerm at hT
    rw [htdh,zero_mul,zero_sub,neg_eq_zero] at hT
    exact (mul_eq_zero.mp hT).resolve_right hdh
  have hProp : A s h*A l d=A s d*A l h := by
    rw [Matrix.mul_apply,hs,S.Bhr,S.Bhk] at htdh hhd
    have he : B h s*(A s h*A l d-A s d*A l h)=0 := by
      linear_combination A l d*htdh-A l h*hhd
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left S.Bhs)
  have ha : (A.submatrix ![r,s,l] ![g,h,d]).det≠0 := by
    have he : (A.submatrix ![r,s,l] ![g,h,d]).det= -A r h*A s g*A l d := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,Agl,S.Adr]
      linear_combination A r g*hProp
    rw [he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr S.Ahr) S.Ags) S.Adl
  have hb : (B.submatrix ![g,h,d] ![r,s,l]).det≠0 := by
    have he : (B.submatrix ![g,h,d] ![r,s,l]).det=B g r*B h s*B d l := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,S.Bgs,S.Bhr,S.Bdr,S.Bds]
    rw [he]; exact mul_ne_zero (mul_ne_zero S.Bgr S.Bhs) S.Bdl
  apply ordered_all_retain_impossible A B hMin hrs hrl hrk hsl hsk (Ne.symm hkl)
    ⟨ha,hb⟩ hFull
  intro i
  fin_cases i
  · exact ⟨0,mul_ne_zero S.Agr S.Bgr⟩
  · exact ⟨1,mul_ne_zero S.Ahs S.Bhs⟩
  · exact ⟨2,mul_ne_zero S.Adl S.Bdl⟩

end DistinctRetainShape

theorem minimum_distinct_retain_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {g h d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h d) (hFull : PairedFull A B g h d q)
    (hg : A r g*B g r≠0) (hh : A s h*B h s≠0) (hd : A l d*B d l≠0)
    (hgo : A s g*B g s=0) (hho : A r h*B h r=0)
    (hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0)
    (htd : (B*A) d d≠0) : False := by
  have hNo := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  have he : (A r g*A s h-A r h*A s g)*(B g r*B h s-B g s*B h r)=0 :=
    ordered_minor_product_zero hNo 0 1 0 1 hg
  rcases mul_eq_zero.mp he with ha|hb
  · rcases distinct_retain_shape_fixed A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull hg hh hd hgo hho hdo
      (sub_eq_zero.mp ha) with S|S
    · exact S.impossible hMin hrs hrk hrl hsk hsl hkl hFull htd
    · exact S.impossible hMin (Ne.symm hrs) hsk hsl hrk hrl hkl (pairedFull_swap_first_two hFull) htd
  · let A' := B.transpose
    let B' := A.transpose
    have hMin' := minimum_transpose A B hMin
    have htd' : (B'*A') d d≠0 := by change (A.transpose*B.transpose) d d≠0; rw [←Matrix.transpose_mul]; exact htd
    have hTriple' : PairedTriple A' B' r s k g h d := pairedTriple_transpose hTriple
    have hFull' : PairedFull A' B' g h d q := pairedFull_transpose hFull
    have hProp : A' r g*A' s h=A' r h*A' s g := by
      change B g r*B h s=B h r*B g s
      linear_combination hb
    rcases distinct_retain_shape_fixed A' B' hMin' hrs hrk hrl hsk hsl hkl hTriple' hFull'
      (by simpa [A',B',mul_comm] using hg) (by simpa [A',B',mul_comm] using hh)
      (by simpa [A',B',mul_comm] using hd) (by simpa [A',B',mul_comm] using hgo)
      (by simpa [A',B',mul_comm] using hho) (by simpa [A',B',mul_comm] using hdo) hProp with S|S
    · exact S.impossible hMin' hrs hrk hrl hsk hsl hkl hFull' htd'
    · exact S.impossible hMin' (Ne.symm hrs) hsk hsl hrk hrl hkl (pairedFull_swap_first_two hFull') htd'

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_distinct_retain_impossible
