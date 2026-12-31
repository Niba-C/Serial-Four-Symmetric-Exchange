import SafeSerialFour.SafeCharFour
import SafeSerialFour.DistinctRetainFinish

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem pairedFull_swap_middle [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h p q : J}
    (hFull : PairedFull A B g h p q) : PairedFull A B g p h q := by
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four 0 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [e0,e1,e2,e3] using pairedFull_permute_labels hFull e

/-- A retaining donor active on two local rows must have both factors
zero on the third row, by the dense-local reach theorem. -/
theorem retaining_double_zero_third [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {g h d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h d) (hFull : PairedFull A B g h d q)
    (hr : A r g*B g r≠0) (hs : A s g*B g s≠0) :
    A k g=0∧B g k=0 := by
  by_contra hn
  have he : A k g≠0∨B g k≠0 := by tauto
  obtain ⟨a,b,p,hR⟩ := dense_local3_reach_two
    (A.submatrix ![r,s,k] ![g,h,d]) (B.submatrix ![g,h,d] ![r,s,k]) hTriple.1 hTriple.2
    (i:=0) (j:=1) (k:=2) (g:=0) (by decide) (by decide) (by decide) hr hs he
  exact ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull a b 0 p hR

theorem double_retain_fixed [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {o g d q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k o g d) (hFull : PairedFull A B o g d q)
    (hor : A r o*B o r≠0) (hos : A s o*B o s≠0)
    (hg : A r g*B g r≠0) (hgs : A s g*B g s=0)
    (hd : A l d*B d l≠0)
    (hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0)
    (ho : A k o=0∧B o k=0)
    (hProp : A r o*A s g=A r g*A s o) : False := by
  have hsSum (v : Fin 4→K) := sum_four_distinct v hrs hrk hrl hsk hsl hkl
  obtain ⟨Aor,Bor⟩ := mul_ne_zero_iff.mp hor
  obtain ⟨Aos,Bos⟩ := mul_ne_zero_iff.mp hos
  obtain ⟨Agr,Bgr⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨Adl,Bdl⟩ := mul_ne_zero_iff.mp hd
  have Ags : A s g≠0 := by
    intro hz
    rw [hz,mul_zero] at hProp
    exact mul_ne_zero Agr Aos hProp.symm
  have Bgs := (mul_eq_zero.mp hgs).resolve_left Ags
  have hNo := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  have Agk : A k g≠0 := by
    intro hz
    let X := A.submatrix (![r,s,k] : Fin 3→Fin 4) (![o,g,d] : Fin 3→J)
    have he := det_minorA3 X 0 1 2 0 1 2
    have hX : (X.submatrix ![0,1,2] ![0,1,2]).det=X.det := by
      have hId : (![0,1,2] : Fin 3→Fin 3)=id := by funext i; fin_cases i <;> rfl
      rw [hId,Matrix.submatrix_id_id]
    rw [hX] at he
    change (A r o*A s g-A r g*A s o)*_ - _*(A r o*A k g-A r g*A k o)=A r o*X.det at he
    rw [hProp,sub_self,hz,ho.1,mul_zero,mul_zero,sub_zero,zero_mul,mul_zero,sub_self] at he
    exact mul_ne_zero Aor hTriple.1 he.symm
  have Bgk : B g k=0 := by
    have he : (A r o*A k g-A r g*A k o)*(B o r*B g k-B o k*B g r)=0 :=
      ordered_minor_product_zero hNo 0 2 0 1 hor
    rw [ho.1,ho.2,mul_zero,sub_zero,zero_mul,sub_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero Aor Agk))).resolve_left Bor
  have Bdk : B d k≠0 := by
    intro hz; apply hTriple.2; rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply,ho.2,Bgk,hz]
  have Adk := (mul_eq_zero.mp hdo.2.2).resolve_right Bdk
  have Adr : A r d=0 := by
    have he : (A r g*A k d-A r d*A k g)*(B g r*B d k-B g k*B d r)=0 :=
      ordered_minor_product_zero hNo 0 2 1 2 hg
    rw [Adk,Bgk,mul_zero,zero_sub,zero_mul,sub_zero] at he
    exact (mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (mul_ne_zero Bgr Bdk)))).resolve_right Agk
  have Ads : A s d≠0 := by
    intro hz; apply hTriple.1; rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply,Adr,hz,Adk]
  have Bds := (mul_eq_zero.mp hdo.2.1).resolve_left Ads
  have Bdr : B d r=0 := by
    have he : (A r o*A s d-A r d*A s o)*(B o r*B d s-B o s*B d r)=0 :=
      ordered_minor_product_zero hNo 0 1 0 2 hor
    rw [Adr,Bds,zero_mul,sub_zero,mul_zero,zero_sub] at he
    exact (mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero Aor Ads)))).resolve_left Bos
  have Bgl : B g l≠0 := by
    obtain ⟨_,⟨i,hir,hi⟩⟩ := minimum_no_pure_active A B hMin Agr Bgr
    rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
    · exact False.elim (hir he)
    · exact False.elim (hi (he.symm ▸ Bgs))
    · exact False.elim (hi (he.symm ▸ Bgk))
    · exact he ▸ hi
  have Agl : A l g=0 := by
    obtain ⟨i,hi⟩ := (minimum_no_dense_any A B hMin g).1
    rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl i with he|he|he|he
    · exact False.elim (Agr (he ▸ hi))
    · exact False.elim (Ags (he ▸ hi))
    · exact False.elim (Agk (he ▸ hi))
    · exact he ▸ hi
  have hto : (B*A) o o=0 := by
    by_contra ht
    obtain ⟨p,_,P,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin o ht hrs hor hos
    obtain ⟨i,j,_,_,_,_,_,hi,_,_,hj,_,_,_,_,hall⟩ := P.witness
    rcases hall k with he|he|he|he
    · exact hrk he.symm
    · exact hsk he.symm
    · exact hi (he ▸ ho.1)
    · exact hj (he ▸ ho.2)
  have hol : A l o*B o l=0 := by
    by_contra hn
    obtain ⟨i,j,hij,hi,hj,hAll⟩ := minimum_O_two_active A B hMin o hto ⟨r,hor⟩
    rcases hAll r hor with he|he <;> rcases hAll s hos with he'|he'
    · exact hrs (he.trans he'.symm)
    · exact (hAll l hn).elim (fun h=>hrl (he.trans h.symm)) (fun h=>hsl (he'.trans h.symm))
    · exact (hAll l hn).elim (fun h=>hsl (he'.trans h.symm)) (fun h=>hrl (he.trans h.symm))
    · exact hrs (he.trans he'.symm)
  have Aol : A l o=0 := by
    by_contra hn
    have Bol := (mul_eq_zero.mp hol).resolve_left hn
    have hod : (B*A) o d≠0 := by
      rw [Matrix.mul_apply,hsSum,Adr,Adk,ho.2,Bol]
      simpa using mul_ne_zero Bos Ads
    have hdo' : (B*A) d o≠0 := by
      rw [Matrix.mul_apply,hsSum,Bdr,Bds,ho.1]
      simpa using mul_ne_zero Bdl hn
    have hz := minimum_zero_trace_active_all_pair_zero A B hMin o hto ⟨r,hor⟩ d
    unfold pairTerm at hz
    rw [hto,zero_mul,zero_sub,neg_eq_zero] at hz
    exact mul_ne_zero hod hdo' hz
  have hR : (framePair A B o d).Reach s l := by
    refine ⟨?_,Or.inl (Or.inl hos)⟩
    change (A s o*A l d-A s d*A l o)*(B o s*B d l-B o l*B d s)≠0
    rw [Aol,Bds,mul_zero,sub_zero,mul_zero,sub_zero]
    exact mul_ne_zero (mul_ne_zero Aos Adl) (mul_ne_zero Bos Bdl)
  have ha : (A.submatrix ![s,l,k] ![o,d,g]).det≠0 := by
    have he : (A.submatrix ![s,l,k] ![o,d,g]).det=A s o*A l d*A k g := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,Aol,Agl,ho.1,Adk]
    rw [he]; exact mul_ne_zero (mul_ne_zero Aos Adl) Agk
  have hb : (B.submatrix ![o,d,g] ![s,l,k]).det≠0 := by
    have he : (B.submatrix ![o,d,g] ![s,l,k]).det= -B o s*B d k*B g l := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,ho.2,Bgs,Bgk,Bds]
    rw [he]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Bos) Bdk) Bgl
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 hsl hsk (Ne.symm hrs) (Ne.symm hkl)
    (Ne.symm hrl) (Ne.symm hrk) hR ⟨ha,hb⟩ (pairedFull_swap_middle hFull))

end
end SafeSerialFour

#print axioms SafeSerialFour.double_retain_fixed
