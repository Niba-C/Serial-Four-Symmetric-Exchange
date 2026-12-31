import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleBlockCut
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

/-- A contributing inactive donor in a sum-zero row plane cannot
interact nontrivially with an active label whose center lies in the
contributor's column support: the exact senior partner shape would
have a pure row, incompatible with row sum zero. -/
theorem inactive_sumzero_cross_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {d n : J} {i : Fin 4}
    (hdIn : ¬IsActive A B d) (hSum : ∑t : Fin 4,B d t=0)
    (hN : A i n*B n i≠0) (hd : A i d≠0)
    (hdn : (B*A) d n≠0) : (B*A) n d=0 := by
  by_contra hn
  have ht := gram_trace_zero_of_inactive A B hdIn
  have hT : pairTerm (B*A) n d≠0 := by simp [pairTerm,ht,hn,hdn]
  obtain ⟨j,P⟩ := center_row_partner A B hMin hN hT hd
  rw [Finset.sum_eq_single j] at hSum
  · exact P.dAj hSum
  · intro t _ ht
    exact P.dPure t ht
  · simp

theorem cut_contributor_no_pure [SafeCharFour K] (hMin : MinimumFailure A B)
    {d : J} (hdIn : ¬IsActive A B d) (hSum : ∑t : Fin 4,B d t=0)
    (hdn : ∀n,IsActive A B n→(B*A) d n≠0) :
    ∀i,A i d≠0→∃j≠i,A j d≠0 := by
  intro i hi
  by_contra hnPure
  push_neg at hnPure
  obtain ⟨n,hn⟩ := identity_active_at A B hMin i
  have hnAct : IsActive A B n := ⟨i,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩
  have he := inactive_sumzero_cross_zero hMin hdIn hSum hn hi (hdn n hnAct)
  rw [Matrix.mul_apply,Finset.sum_eq_single i] at he
  · exact mul_ne_zero (mul_ne_zero_iff.mp hn).2 hi he
  · intro j _ hj; rw [hnPure j hj,mul_zero]
  · simp

theorem cut_contributor_no_three [SafeCharFour K] (hMin : MinimumFailure A B)
    {d : J} (hdIn : ¬IsActive A B d)
    (hNoPure : ∀i,A i d≠0→∃j≠i,A j d≠0)
    {i j k : Fin 4} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hi : B d i≠0) (hj : B d j≠0) (hk : B d k≠0) : False := by
  have hai := (mul_eq_zero.mp (no_active_prod A B hdIn i)).resolve_right hi
  have haj := (mul_eq_zero.mp (no_active_prod A B hdIn j)).resolve_right hj
  have hak := (mul_eq_zero.mp (no_active_prod A B hdIn k)).resolve_right hk
  obtain ⟨l,hil,hjl,hkl⟩ := PairData.exists_fourth i j k hij hik hjk
  obtain ⟨t,ht⟩ := (minimum_bilateral A B hMin).1 d
  have hAl : A l d≠0 := by
    rcases four_exhaust hij (Ne.symm hik) (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) hkl t with he|he|he|he
    · exact False.elim (ht (he.symm ▸ hai))
    · exact False.elim (ht (he.symm ▸ haj))
    · exact False.elim (ht (he.symm ▸ hak))
    · exact he ▸ ht
  obtain ⟨u,hul,hu⟩ := hNoPure l hAl
  rcases four_exhaust hij (Ne.symm hik) (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) hkl u with he|he|he|he
  · exact hu (he.symm ▸ hai)
  · exact hu (he.symm ▸ haj)
  · exact hu (he.symm ▸ hak)
  · exact hul he

namespace BlockDonor
variable {g h : J} {i ip j jp : Fin 4}
variable (G : BlockDonor A B g i ip j jp) (H : BlockDonor A B h j jp i ip)
include G H

/-- A three-coordinate row at the first center forces every donor
centered in the opposite block to target that center, not its mate. -/
theorem other_block_target [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B) (hTriple : AllActiveTripleZero A B)
    (hEq : ∀ n,IsActive A B n→ A i n=A ip n∧A j n=A jp n)
    (hii : i≠ip) (hij : i≠j) (hij' : i≠jp)
    (hipj : ip≠j) (hipj' : ip≠jp) (hjj : j≠jp)
    (hBgJ : B g j≠0) (hBgJp : B g jp≠0) : B h ip=0 := by
  by_contra hBhIp
  obtain ⟨d,hdIn,⟨a,b,he⟩,hdN,hdPhi⟩ := G.block_cut_contributor H hMin hTrace hTriple hEq
    hii hij hij' hipj hipj' hjj hBgJ hBgJp hBhIp
  have hSum : ∑t : Fin 4,B d t=0 := by
    rw [sum_four_distinct _ hii hij hij' hipj hipj' hjj]
    simp only [he,G.Bip,H.Bip,mul_zero,zero_add,add_zero]
    linear_combination a*G.Bsum+b*H.Bsum
  have hNoPure := cut_contributor_no_pure hMin hdIn hSum hdN
  have hNoThree {r s t : Fin 4} (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
      (hr : B d r≠0) (hs : B d s≠0) (ht : B d t≠0) : False :=
    cut_contributor_no_three hMin hdIn hNoPure hrs hrt hst hr hs ht
  have hEval : evalRow A.transpose d (fun t=>B h j*B g t+B g i*B h t)=
      B h j*(B*A) g d+B g i*(B*A) h d := by
    rw [pairPlane_eval A.transpose d (fun t=>B g t) (fun t=>B h t) _ _ _ (fun _=>rfl),
      eval_transpose_row,eval_transpose_row]
  have ha0 : a=0→b≠0 := by
    intro hz hz'
    obtain ⟨t,ht⟩ := (minimum_bilateral A B hMin).2 d
    exact ht (by rw [he t,hz,hz',zero_mul,zero_mul,add_zero])
  by_cases ha : a=0
  · have hb := ha0 ha
    have BdIp : B d ip≠0 := by rw [he ip,ha,zero_mul,zero_add]; exact mul_ne_zero hb hBhIp
    have BdJ : B d j≠0 := by rw [he j,ha,zero_mul,zero_add]; exact mul_ne_zero hb H.Bi
    have BhI : B h i=0 := by
      by_contra hn
      have BdI : B d i≠0 := by rw [he i,ha,zero_mul,zero_add]; exact mul_ne_zero hb hn
      exact hNoThree hii hij hipj BdI BdIp BdJ
    have AdIp := (mul_eq_zero.mp (no_active_prod A B hdIn ip)).resolve_right BdIp
    have AdJ := (mul_eq_zero.mp (no_active_prod A B hdIn j)).resolve_right BdJ
    have AdI : A i d≠0 := by
      intro hz
      obtain ⟨t,ht⟩ := (minimum_bilateral A B hMin).1 d
      have hAJP : A jp d≠0 := by
        rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj t with hx|hx|hx|hx
        · exact False.elim (ht (hx.symm ▸ hz))
        · exact False.elim (ht (hx.symm ▸ AdIp))
        · exact False.elim (ht (hx.symm ▸ AdJ))
        · exact hx ▸ ht
      obtain ⟨t,ht,ht'⟩ := hNoPure jp hAJP
      rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj t with hx|hx|hx|hx
      · exact ht' (hx.symm ▸ hz)
      · exact ht' (hx.symm ▸ AdIp)
      · exact ht' (hx.symm ▸ AdJ)
      · exact ht hx
    have hgd := inactive_sumzero_cross_zero hMin hdIn hSum (mul_ne_zero G.Ai G.Bi) AdI (hdN g G.active)
    have hhd : (B*A) h d=0 := by
      rw [Matrix.mul_apply,sum_four_distinct _ hii hij hij' hipj hipj' hjj,BhI,H.Bip,AdIp,AdJ]
      ring
    exact hdPhi (by rw [hEval,hgd,hhd,mul_zero,mul_zero,add_zero])
  · by_cases hb : b=0
    · have Bdi : B d i≠0 := by rw [he i,hb,zero_mul,add_zero]; exact mul_ne_zero ha G.Bi
      have Bdj : B d j≠0 := by rw [he j,hb,zero_mul,add_zero]; exact mul_ne_zero ha hBgJ
      have Bdjp : B d jp≠0 := by rw [he jp,hb,zero_mul,add_zero]; exact mul_ne_zero ha hBgJp
      exact hNoThree hij hij' hjj Bdi Bdj Bdjp
    · have BdIp : B d ip≠0 := by rw [he ip,G.Bip,mul_zero,zero_add]; exact mul_ne_zero hb hBhIp
      have BdJp : B d jp≠0 := by rw [he jp,H.Bip,mul_zero,add_zero]; exact mul_ne_zero ha hBgJp
      have AdIp := (mul_eq_zero.mp (no_active_prod A B hdIn ip)).resolve_right BdIp
      have AdJp := (mul_eq_zero.mp (no_active_prod A B hdIn jp)).resolve_right BdJp
      have both : A i d≠0∧A j d≠0 := by
        obtain ⟨t,ht⟩ := (minimum_bilateral A B hMin).1 d
        have helper (hAi : A i d≠0) : A j d≠0 := by
          obtain ⟨u,hu,hu'⟩ := hNoPure i hAi
          rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj u with hx|hx|hx|hx
          · exact False.elim (hu hx)
          · exact False.elim (hu' (hx.symm ▸ AdIp))
          · exact hx ▸ hu'
          · exact False.elim (hu' (hx.symm ▸ AdJp))
        rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj t with hx|hx|hx|hx
        · exact ⟨hx ▸ ht,helper (hx ▸ ht)⟩
        · exact False.elim (ht (hx.symm ▸ AdIp))
        · obtain ⟨u,hu,hu'⟩ := hNoPure j (hx ▸ ht)
          rcases four_exhaust hii (Ne.symm hij) (Ne.symm hipj) (Ne.symm hij') (Ne.symm hipj') hjj u with hy|hy|hy|hy
          · exact ⟨hy ▸ hu',hx ▸ ht⟩
          · exact False.elim (hu' (hy.symm ▸ AdIp))
          · exact False.elim (hu hy)
          · exact False.elim (hu' (hy.symm ▸ AdJp))
        · exact False.elim (ht (hx.symm ▸ AdJp))
      have hgd := inactive_sumzero_cross_zero hMin hdIn hSum (mul_ne_zero G.Ai G.Bi) both.1 (hdN g G.active)
      have hhd := inactive_sumzero_cross_zero hMin hdIn hSum (mul_ne_zero H.Ai H.Bi) both.2 (hdN h H.active)
      exact hdPhi (by rw [hEval,hgd,hhd,mul_zero,mul_zero,add_zero])

end BlockDonor
end
end SafeSerialFour

#print axioms SafeSerialFour.BlockDonor.other_block_target
