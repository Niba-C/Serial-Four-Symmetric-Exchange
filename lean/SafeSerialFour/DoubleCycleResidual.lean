import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleCyclePartner
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

structure CycleBlockData (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (r s k l : Fin 4) (g h p q : J) : Prop where
  hrs : r≠s
  hrk : r≠k
  hrl : r≠l
  hsk : s≠k
  hsl : s≠l
  hkl : k≠l
  G : BlockDonor A B g r s k l
  H : BlockDonor A B h s r l k
  P : BlockDonor A B p k l s r
  Q : BlockDonor A B q l k r s
  Bg : B g l=0
  Bh : B h k=0
  Bp : B p r=0
  Bq : B q s=0

namespace CycleBlockData
variable {r s k l : Fin 4} {g h p q : J}
variable (C : CycleBlockData A B r s k l g h p q)
include C

def F (_C : CycleBlockData A B r s k l g h p q) (d : J) : K :=
  (A k d-A s d)*B d l+(A l d-A r d)*B d k

structure ResShape (_C : CycleBlockData A B r s k l g h p q) (d : J) : Prop where
  Ak : A k d=0
  Al : A l d=0
  Br : B d r=0
  Bs : B d s=0
  Bsum : B d k+B d l=0
  Bk : B d k≠0
  Adiff : A r d≠A s d

theorem residual_shape {d : J} (hdIn : ¬IsActive A B d)
    (hTg : pairTerm (B*A) g d=0) (hTh : pairTerm (B*A) h d=0)
    (hTp : pairTerm (B*A) p d=0) (hTq : pairTerm (B*A) q d=0)
    (hF : C.F d≠0) : C.ResShape d := by
  have ht := gram_trace_zero_of_inactive A B hdIn
  have hOne (e : J) {a b c e' : Fin 4} (D : BlockDonor A B e a b c e')
      (hab : a≠b) (hac : a≠c) (hae : a≠e') (hbc : b≠c) (hbe : b≠e') (hce : c≠e')
      (hB : B e e'=0) (hT : pairTerm (B*A) e d=0) :
      (A a d-A c d)*(B d a+B d b)=0 := by
    unfold pairTerm at hT
    rw [ht,mul_zero,zero_sub,neg_eq_zero,D.cross_eval_col hab hac hae hbc hbe hce d,
      D.cross_eval_row_target hab hac hae hbc hbe hce d hB] at hT
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact mul_ne_zero (mul_ne_zero D.Bi ha) (mul_ne_zero D.Ai hb) hT
  have hg := hOne g C.G C.hrs C.hrk C.hrl C.hsk C.hsl C.hkl C.Bg hTg
  have hh := hOne h C.H (Ne.symm C.hrs) C.hsl C.hsk C.hrl C.hrk (Ne.symm C.hkl) C.Bh hTh
  have hp := hOne p C.P C.hkl (Ne.symm C.hsk) (Ne.symm C.hrk) (Ne.symm C.hsl) (Ne.symm C.hrl)
    (Ne.symm C.hrs) C.Bp hTp
  have hq := hOne q C.Q (Ne.symm C.hkl) (Ne.symm C.hrl) (Ne.symm C.hsl) (Ne.symm C.hrk)
    (Ne.symm C.hsk) C.hrs C.Bq hTq
  have hOr : (A k d-A s d)*B d l≠0∨(A l d-A r d)*B d k≠0 := by
    by_contra hn
    push_neg at hn
    exact hF (by unfold F; rw [hn.1,hn.2,add_zero])
  have common : A k d=0∧A l d=0∧B d r=0∧B d s=0∧B d k+B d l=0∧B d k≠0 := by
    rcases hOr with h|h
    · obtain ⟨ha,hbl⟩ := mul_ne_zero_iff.mp h
      have hSum := (mul_eq_zero.mp hp).resolve_left ha
      have hbk : B d k≠0 := by
        intro hz
        exact hbl (by simpa [hz] using hSum)
      have hAk := (mul_eq_zero.mp (no_active_prod A B hdIn k)).resolve_right hbk
      have hAl := (mul_eq_zero.mp (no_active_prod A B hdIn l)).resolve_right hbl
      have hAs : A s d≠0 := by
        intro hz
        exact ha (by rw [hAk,hz,sub_self])
      have hBs := (mul_eq_zero.mp (no_active_prod A B hdIn s)).resolve_left hAs
      rw [hAl,hBs,sub_zero,zero_add] at hh
      exact ⟨hAk,hAl,(mul_eq_zero.mp hh).resolve_left hAs,hBs,hSum,hbk⟩
    · obtain ⟨ha,hbk⟩ := mul_ne_zero_iff.mp h
      have hSum' := (mul_eq_zero.mp hq).resolve_left ha
      have hbl : B d l≠0 := by
        intro hz
        exact hbk (by simpa [hz] using hSum')
      have hAk := (mul_eq_zero.mp (no_active_prod A B hdIn k)).resolve_right hbk
      have hAl := (mul_eq_zero.mp (no_active_prod A B hdIn l)).resolve_right hbl
      have hAr : A r d≠0 := by
        intro hz
        exact ha (by rw [hAl,hz,sub_self])
      have hBr := (mul_eq_zero.mp (no_active_prod A B hdIn r)).resolve_left hAr
      rw [hAk,hBr,sub_zero,zero_add] at hg
      exact ⟨hAk,hAl,hBr,(mul_eq_zero.mp hg).resolve_left hAr,by simpa [add_comm] using hSum',hbk⟩
  obtain ⟨hAk,hAl,hBr,hBs,hSum,hBk⟩ := common
  have hDiff : A r d≠A s d := by
    intro hz
    apply hF
    unfold F
    simp only [hAk,hAl,hz,zero_sub]
    linear_combination -(A s d)*hSum
  exact ⟨hAk,hAl,hBr,hBs,hSum,hBk,hDiff⟩

theorem residual_serial [SafeCharFour K] (hMin : MinimumFailure A B)
    {f d : J} (F : C.ResShape f) (D : PureAtom A B d k s) : False := by
  have Gk : B g k= -B g r := by linear_combination C.G.Bsum-C.Bg
  have Ps : B p s= -B p k := by linear_combination C.P.Bsum-C.Bp
  have Fl : B f l= -B f k := by linear_combination F.Bsum
  have hFull : PairedFull A B g p f d := by
    rw [pairedFull_iff_ordered A B C.hrs C.hrk C.hrl C.hsk C.hsl C.hkl]
    constructor
    · have he : (A.submatrix ![r,s,k,l] ![g,p,f,d]).det =
          A r g*A k p*A k d*(A s f-A r f) := by
        rw [det_four]
        simp [Matrix.submatrix_apply,C.G.Aip,C.G.Aj,C.G.Ajp,C.P.Aip,C.P.Aj,C.P.Ajp,
          F.Ak,F.Al,D.A_zero r C.hrk,D.A_zero s C.hsk,D.A_zero l (Ne.symm C.hkl)]
        ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero C.G.Ai C.P.Ai) D.A_ne) (sub_ne_zero.mpr (Ne.symm F.Adiff))
    · have he : (B.submatrix ![g,p,f,d] ![r,s,k,l]).det =
          -B g r*B p k*B f k*B d s := by
        rw [det_four]
        simp [Matrix.submatrix_apply,C.G.Bip,C.Bg,Gk,C.P.Bip,C.Bp,Ps,F.Br,F.Bs,Fl,
          D.B_zero r C.hrs,D.B_zero k (Ne.symm C.hsk),D.B_zero l (Ne.symm C.hsl)]
        ring
      rw [he]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr C.G.Bi) C.P.Bi) F.Bk) D.B_ne
  have hR : (framePair A B g p).Reach r k := by
    refine ⟨?_,Or.inl (Or.inl (mul_ne_zero C.G.Ai C.G.Bi))⟩
    change (A r g*A k p-A r p*A k g)*(B g r*B p k-B g k*B p r)≠0
    rw [C.P.Ajp,C.G.Aj,zero_mul,sub_zero,C.Bp,mul_zero,sub_zero]
    exact mul_ne_zero (mul_ne_zero C.G.Ai C.P.Ai) (mul_ne_zero C.G.Bi C.P.Bi)
  have ha : (A.submatrix ![r,k,s] ![g,p,f]).det≠0 := by
    have he : (A.submatrix ![r,k,s] ![g,p,f]).det=A r g*A k p*(A s f-A r f) := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.P.Ajp,C.P.Aj,C.G.Aj,C.G.Aip,F.Ak]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero C.G.Ai C.P.Ai) (sub_ne_zero.mpr (Ne.symm F.Adiff))
  have hb : (B.submatrix ![g,p,f] ![r,k,s]).det≠0 := by
    have he : (B.submatrix ![g,p,f] ![r,k,s]).det=B g r*B p k*B f k := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.G.Bip,C.Bp,Ps,F.Br,F.Bs]
    rw [he]
    exact mul_ne_zero (mul_ne_zero C.G.Bi C.P.Bi) F.Bk
  exact minimum_noFlag A B hMin (serialFlag_of_reached_chain4 C.hrk C.hrs C.hrl (Ne.symm C.hsk)
    C.hkl C.hsl hR ⟨ha,hb⟩ hFull)

end CycleBlockData
end
end SafeSerialFour

#print axioms SafeSerialFour.CycleBlockData.residual_serial
