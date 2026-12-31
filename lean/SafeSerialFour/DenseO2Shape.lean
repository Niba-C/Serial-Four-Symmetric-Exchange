import SafeSerialFour.SafeCharFour
import SafeSerialFour.DenseO2Patterns

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure DenseO2At (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g : J) (r s k l : Fin 4) (δ : K) : Prop where
  hrs : r≠s
  hrk : r≠k
  hrl : r≠l
  hsk : s≠k
  hsl : s≠l
  hkl : k≠l
  delta_ne : δ≠0
  col : ∀ i,A i g=1
  row_r : B g r=δ
  row_s : B g s= -δ
  row_k : B g k=0
  row_l : B g l=0

namespace DenseO2At
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {g : J} {r s k l : Fin 4} {δ : K}
variable (H : DenseO2At A B g r s k l δ)
include H

theorem sum (v : Fin 4→K) : (∑ i,v i)=v r+v s+v k+v l :=
  sum_four_distinct v H.hrs H.hrk H.hrl H.hsk H.hsl H.hkl

theorem out (d : J) : (B*A) g d=δ*(A r d-A s d) := by
  rw [Matrix.mul_apply,H.sum]
  simp [H.row_r,H.row_s,H.row_k,H.row_l]
  ring

theorem incoming (d : J) : (B*A) d g=B d r+B d s+B d k+B d l := by
  rw [Matrix.mul_apply,H.sum]
  simp [H.col]

theorem trace_zero : (B*A) g g=0 := by simp [H.out,H.col]

theorem no_recip [SafeCharFour K] (hMin : MinimumFailure A B) (d : J) :
    (B*A) g d*(B*A) d g=0 := by
  have ht := minimum_zero_trace_active_all_pair_zero A B hMin g H.trace_zero
    ⟨r,by simp [H.col,H.row_r,H.delta_ne]⟩ d
  simpa [pairTerm,H.trace_zero] using ht

theorem swapRS : DenseO2At A B g s r k l (-δ) :=
  ⟨Ne.symm H.hrs,H.hsk,H.hsl,H.hrk,H.hrl,H.hkl,neg_ne_zero.mpr H.delta_ne,
    H.col,H.row_s,by simp [H.row_r],H.row_k,H.row_l⟩

theorem swapKL : DenseO2At A B g r s l k δ :=
  ⟨H.hrs,H.hrl,H.hrk,H.hsl,H.hsk,Ne.symm H.hkl,H.delta_ne,H.col,H.row_r,H.row_s,H.row_l,H.row_k⟩

theorem coincident_or_distinct (i : Fin 4) : i=r∨i=s∨i=k∨i=l :=
  four_exhaust H.hrs (Ne.symm H.hrk) (Ne.symm H.hsk)
    (Ne.symm H.hrl) (Ne.symm H.hsl) H.hkl i

/-- Once the residual pair orientation is chosen, the cycle forces the
universal exact support pattern. -/
theorem pattern_of_cross [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p q : J} (hFull : PairedFull A B g h p q)
    (hgh : (B*A) g h≠0) (hpg : (B*A) p g≠0)
    (hAk : A k h≠A r h) (hAl : A l h=A r h)
    (hBk : B h k=0) (hBl : B h l≠0)
    (pAk : A k p=A r p) (pAl : A l p≠A r p)
    (pBk : B p k≠0) (pBl : B p l=0) :
    DenseCyclePattern A B h p r s k l := by
  have hDiff : A r h≠A s h := by
    rw [H.out] at hgh
    exact sub_ne_zero.mp (mul_ne_zero_iff.mp hgh).2
  have hHg : (B*A) h g=0 := (mul_eq_zero.mp (H.no_recip hMin h)).resolve_left hgh
  have hBsum : B h r+B h s+B h l=0 := by
    rw [H.incoming,hBk,add_zero] at hHg
    exact hHg
  have hGp : (B*A) g p=0 := (mul_eq_zero.mp (H.no_recip hMin p)).resolve_right hpg
  have pAs : A r p=A s p := by
    rw [H.out] at hGp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hGp).resolve_left H.delta_ne)
  have hAs : A k h=A s h := by
    by_contra hh
    have hA3 : (A.submatrix ![s,k,l] ![g,h,p]).det≠0 := by
      rw [triple_detA_dense _ _ _ _ _ _ _ H.col,←pAs,pAk,sub_self,zero_mul,sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr hh) (sub_ne_zero.mpr pAl)
    have hB3 : (B.submatrix ![g,h,p] ![s,k,l]).det≠0 := by
      rw [triple_detB_pure _ _ _ _ _ _ _ H.row_k H.row_l,H.row_s,hBk,pBl,zero_mul,zero_sub]
      exact mul_ne_zero (neg_ne_zero.mpr H.delta_ne) (neg_ne_zero.mpr (mul_ne_zero hBl pBk))
    have hR : (framePair A B g h).Reach s l := by
      refine ⟨?_,Or.inl (Or.inl (by simp [framePair,PairData.alpha,H.col,H.row_s,H.delta_ne]))⟩
      change (A s g*A l h-A s h*A l g)*(B g s*B h l-B g l*B h s)≠0
      rw [H.col,H.col,H.row_l,H.row_s,hAl,one_mul,mul_one,zero_mul,sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr hDiff) (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) hBl)
    exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 H.hsl H.hsk (Ne.symm H.hrs)
      (Ne.symm H.hkl) (Ne.symm H.hrl) (Ne.symm H.hrk) hR
      (triple_row_swap_last ⟨hA3,hB3⟩) hFull)
  have pBsum : B p r+B p s=0 := by
    by_contra hsum
    have hA3 : (A.submatrix ![r,s,l] ![g,h,p]).det≠0 := by
      rw [triple_detA_dense _ _ _ _ _ _ _ H.col,←pAs,hAl,sub_self,zero_mul,sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hDiff)) (sub_ne_zero.mpr pAl)
    have hB3 : (B.submatrix ![g,h,p] ![r,s,l]).det≠0 := by
      have he : (B.submatrix ![g,h,p] ![r,s,l]).det = -δ*B h l*(B p r+B p s) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,H.row_r,H.row_s,H.row_l,pBl]
        ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) hBl) hsum
    have hR : (framePair A B g h).Reach r s := by
      refine ⟨?_,Or.inl (Or.inl (by simp [framePair,PairData.alpha,H.col,H.row_r,H.delta_ne]))⟩
      have he : (framePair A B g h).minorB r s = -δ*B h l := by
        change B g r*B h s-B g s*B h r= -δ*B h l
        rw [H.row_r,H.row_s]
        linear_combination δ*hBsum
      unfold PairData.pairWeight
      rw [he]
      exact mul_ne_zero (by simpa [PairData.minorA,framePair,H.col] using sub_ne_zero.mpr (Ne.symm hDiff))
        (mul_ne_zero (neg_ne_zero.mpr H.delta_ne) hBl)
    exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 H.hrs H.hrl H.hrk
      H.hsl H.hsk (Ne.symm H.hkl) hR ⟨hA3,hB3⟩ hFull)
  have pTrace : (B*A) p p=A r p*B p k := by
    rw [Matrix.mul_apply,H.sum,←pAs,pAk,pBl]
    have he := pBsum
    linear_combination A r p*he
  have pAr : A r p=0 := by
    by_contra hh
    have ht : (B*A) p p≠0 := by rw [pTrace]; exact mul_ne_zero hh pBk
    have hpAs : A s p≠0 := pAs ▸ hh
    have hpAk : A k p≠0 := pAk.symm ▸ hh
    obtain ⟨_,⟨i,hik,hi⟩⟩ := minimum_no_pure_active A B hMin hpAk pBk
    obtain ⟨hpr,hps⟩ : B p r≠0∧B p s≠0 := by
      rcases H.coincident_or_distinct i with he|he|he|he
      · have hn : B p r≠0 := he ▸ hi
        exact ⟨hn,fun hz=>hn (by simpa [hz] using pBsum)⟩
      · have hn : B p s≠0 := he ▸ hi
        exact ⟨fun hz=>hn (by simpa [hz] using pBsum),hn⟩
      · exact False.elim (hik he)
      · exact False.elim (hi (he.symm ▸ pBl))
    obtain ⟨d,_,_,_,_,hact⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin p ht H.hrs
      (mul_ne_zero hh hpr) (mul_ne_zero hpAs hps)
    exact (hact k (mul_ne_zero hpAk pBk)).elim (Ne.symm H.hrk) (Ne.symm H.hsk)
  exact ⟨hDiff,hAs,hAl,hBk,hBl,hBsum,pAr,pAs ▸ pAr,pAk.trans pAr,
    fun h=>pAl (h.trans pAr.symm),pBsum,pBk,pBl⟩

/-- Every feasible triple in the indicated orientation gives one of the
two missing-row orderings of the exact cycle pattern. -/
theorem pattern_from_triple [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p q : J} (hFull : PairedFull A B g h p q) (h3 : PairedTriple A B r k l g h p)
    (hgh : (B*A) g h≠0) (hpg : (B*A) p g≠0) :
    DenseCyclePattern A B h p r s k l ∨ DenseCyclePattern A B h p r s l k := by
  rcases dense_cycle_residual_cross A B (minimum_noFlag A B hMin) H.hrs H.hrk H.hrl
    H.hsk H.hsl H.hkl H.col (by rw [H.row_r]; exact H.delta_ne) H.row_k H.row_l h3 hFull with h|h
  · exact Or.inl (H.pattern_of_cross hMin hFull hgh hpg h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
  · exact Or.inr (H.swapKL.pattern_of_cross hMin hFull hgh hpg h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

/-- Any ordered complementary row triple is equivalent to the canonical
succAbove order. -/
theorem reorder_omitted_triple [SafeCharFour K] {i a b c : Fin 4} {h p : J}
    (hai : a≠i) (hbi : b≠i) (hci : c≠i) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h3 : PairedTriple A B (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) g h p) :
    PairedTriple A B a b c g h p := by
  obtain ⟨a',ha'⟩ := Fin.exists_succAbove_eq hai
  obtain ⟨b',hb'⟩ := Fin.exists_succAbove_eq hbi
  obtain ⟨c',hc'⟩ := Fin.exists_succAbove_eq hci
  obtain ⟨e,hea,heb,hec⟩ := exists_perm_three a' b' c'
    (fun he=>hab (ha'.symm.trans ((congrArg i.succAbove he).trans hb')))
    (fun he=>hac (ha'.symm.trans ((congrArg i.succAbove he).trans hc')))
    (fun he=>hbc (hb'.symm.trans ((congrArg i.succAbove he).trans hc')))
  have heA : (A.submatrix ![i.succAbove 0,i.succAbove 1,i.succAbove 2] ![g,h,p]).submatrix e id =
      A.submatrix ![a,b,c] ![g,h,p] := by
    ext u v
    have he' (u : Fin 3) : (![i.succAbove 0,i.succAbove 1,i.succAbove 2] : Fin 3→Fin 4) u = i.succAbove u := by
      fin_cases u <;> rfl
    simp only [Matrix.submatrix_apply,id_eq,he']
    fin_cases u <;> simp [hea,heb,hec,ha',hb',hc']
  have heB : (B.submatrix ![g,h,p] ![i.succAbove 0,i.succAbove 1,i.succAbove 2]).submatrix id e =
      B.submatrix ![g,h,p] ![a,b,c] := by
    ext u v
    have he' (u : Fin 3) : (![i.succAbove 0,i.succAbove 1,i.succAbove 2] : Fin 3→Fin 4) u = i.succAbove u := by
      fin_cases u <;> rfl
    simp only [Matrix.submatrix_apply,id_eq,he']
    fin_cases v <;> simp [hea,heb,hec,ha',hb',hc']
  exact ⟨heA ▸ (row_perm_det_ne_zero _ e).mpr h3.1,heB ▸ (col_perm_det_ne_zero _ e).mpr h3.2⟩

/-- A complementary triple omitting one of the missing rows cannot be
nonsingular: it retains both active rows and the extra column entry. -/
theorem missing_row_triple_forbidden [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p q : J} (hFull : PairedFull A B g h p q) {i : Fin 4}
    (hir : i≠r) (his : i≠s)
    (h3 : PairedTriple A B (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) g h p) : False := by
  let f₀ : Fin 4→J := ![g,h,p,q]
  have hf : Function.Injective f₀ := by
    intro a b he
    by_contra hn
    exact hFull.1 (Matrix.det_zero_of_column_eq (M:=A.submatrix id f₀) hn
      (fun k=>by change A k (f₀ a)=A k (f₀ b); rw [he]))
  let f : Fin 4↪J := ⟨f₀,hf⟩
  have hAf : (A.submatrix id f).det≠0 := hFull.1
  have hBf : (B.submatrix f id).det≠0 := hFull.2
  have hAr : (omitA3 A f i 3).det≠0 := by
    have he : omitA3 A f i 3 = A.submatrix ![i.succAbove 0,i.succAbove 1,i.succAbove 2] ![g,h,p] := by
      ext u v
      fin_cases u <;> fin_cases v <;> rfl
    rw [he]; exact h3.1
  have hBr : (omitB3 B f i 3).det≠0 := by
    have he : omitB3 B f i 3 = B.submatrix ![g,h,p] ![i.succAbove 0,i.succAbove 1,i.succAbove 2] := by
      ext u v
      fin_cases u <;> fin_cases v <;> rfl
    rw [he]; exact h3.2
  obtain ⟨r',hr'⟩ := Fin.exists_succAbove_eq (Ne.symm hir)
  obtain ⟨s',hs'⟩ := Fin.exists_succAbove_eq (Ne.symm his)
  have hne : r'≠s' := fun e=>H.hrs (hr'.symm.trans ((congrArg i.succAbove e).trans hs'))
  obtain ⟨t',hrt,hst⟩ := exists_third3 r' s' hne
  have hrAct : A (i.succAbove r') (f ((3:Fin 4).succAbove (0:Fin 3)))*
      B (f ((3:Fin 4).succAbove (0:Fin 3))) (i.succAbove r')≠0 := by
    change A (i.succAbove r') g*B g (i.succAbove r')≠0
    rw [hr',H.col,H.row_r,one_mul]
    exact H.delta_ne
  have hsAct : A (i.succAbove s') (f ((3:Fin 4).succAbove (0:Fin 3)))*
      B (f ((3:Fin 4).succAbove (0:Fin 3))) (i.succAbove s')≠0 := by
    change A (i.succAbove s') g*B g (i.succAbove s')≠0
    rw [hs',H.col,H.row_s,one_mul]
    exact neg_ne_zero.mpr H.delta_ne
  have htAct : A (i.succAbove t') (f ((3:Fin 4).succAbove (0:Fin 3)))≠0 := by
    change A (i.succAbove t') g≠0
    rw [H.col]
    exact one_ne_zero
  have hDense := inverse_inactive_of_dense_local A B (minimum_noFlag A B hMin) f hAf hBf i 3 0
    (Or.inr ⟨r',s',t',hne,hrt,hst,hrAct,hsAct,Or.inl htAct⟩)
  have h := (inverse_pair_ne_zero_iff A B f hAf hBf i 3).mpr ⟨hAr,hBr⟩
  exact mul_ne_zero h.1 h.2 hDense

/-- Universal support shape of a three-cycle through the dense O2 donor,
allowing the two active and two missing positions to be interchanged. -/
theorem cycle_pattern [SafeCharFour K] (hMin : MinimumFailure A B)
    {h p : J} (hgh : (B*A) g h≠0) (hhp : (B*A) h p≠0) (hpg : (B*A) p g≠0) :
    DenseCyclePattern A B h p r s k l ∨ DenseCyclePattern A B h p r s l k ∨
      DenseCyclePattern A B h p s r k l ∨ DenseCyclePattern A B h p s r l k := by
  have hhg := (mul_eq_zero.mp (H.no_recip hMin h)).resolve_left hgh
  have hgp := (mul_eq_zero.mp (H.no_recip hMin p)).resolve_right hpg
  have hT : tripleTerm (B*A) g h p≠0 := by
    unfold tripleTerm
    simp [H.trace_zero,hhg,hgp,hgh,hhp,hpg]
  obtain ⟨q,hFull⟩ := tripleEndpoint_exists A B hMin.1 hT
  obtain ⟨i,h3⟩ := pairedTriple_exists_of_full hFull hT
  rcases H.coincident_or_distinct i with he|he|he|he
  · subst i
    have h3' := H.reorder_omitted_triple (Ne.symm H.hrs) (Ne.symm H.hrk) (Ne.symm H.hrl)
      H.hsk H.hsl H.hkl h3
    rcases H.swapRS.pattern_from_triple hMin hFull h3' hgh hpg with hh|hh
    · exact Or.inr (Or.inr (Or.inl hh))
    · exact Or.inr (Or.inr (Or.inr hh))
  · subst i
    have h3' := H.reorder_omitted_triple H.hrs (Ne.symm H.hsk) (Ne.symm H.hsl)
      H.hrk H.hrl H.hkl h3
    rcases H.pattern_from_triple hMin hFull h3' hgh hpg with hh|hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
  · subst i
    exact False.elim (H.missing_row_triple_forbidden hMin hFull (Ne.symm H.hrk) (Ne.symm H.hsk) h3)
  · subst i
    exact False.elim (H.missing_row_triple_forbidden hMin hFull (Ne.symm H.hrl) (Ne.symm H.hsl) h3)

end DenseO2At
end
end SafeSerialFour

#print axioms SafeSerialFour.DenseO2At.pattern_of_cross
#print axioms SafeSerialFour.DenseO2At.pattern_from_triple
#print axioms SafeSerialFour.DenseO2At.cycle_pattern
