import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleBlockTargets
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

structure PureAtom (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (d : J) (a b : Fin 4) : Prop where
  A_ne : A a d≠0
  B_ne : B d b≠0
  A_zero : ∀i,i≠a→A i d=0
  B_zero : ∀i,i≠b→B d i=0

theorem PureAtom.same [SafeCharFour K] (hMin : MinimumFailure A B)
    {d e : J} {a b : Fin 4} (D : PureAtom A B d a b) (E : PureAtom A B e a b) : e=d := by
  let c := A a e*B e b/(A a d*B d b)
  apply minimum_proportional_eq A B hMin c
  ext i j
  change A i e*B e j=c*(A i d*B d j)
  by_cases hi : i=a
  · subst i
    by_cases hj : j=b
    · subst j
      dsimp [c]; field_simp [D.A_ne,D.B_ne]
    · rw [D.B_zero j hj,E.B_zero j hj]; simp
  · rw [D.A_zero i hi,E.A_zero i hi]; simp

namespace BlockDonor
variable {g h p : J} {r s k l : Fin 4}
variable (G : BlockDonor A B g r s k l) (H : BlockDonor A B h s r l k)
  (P : BlockDonor A B p k l s r)
include G H P

theorem cycle_partner_shape [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hg : B g l=0) (hh : B h k=0) (hp : B p r=0)
    {d : J} (hT : pairTerm (B*A) g d≠0) : PureAtom A B d k s := by
  have ht := hTrace g G.active
  have hdIn : ¬IsActive A B d := fun hd=>hT (minimum_trace_pair_zero A B hMin g d ht (hTrace d hd))
  have hdtrace := gram_trace_zero_of_inactive A B hdIn
  have Adr : A r d=0 := by
    by_contra hn
    exact G.two_support_overlap_impossible hMin hg hT (Or.inl hn) hrs hrk hrl hsl hkl
  have Bdr : B d r=0 := by
    by_contra hn
    exact G.two_support_overlap_impossible hMin hg hT (Or.inr hn) hrs hrk hrl hsl hkl
  have hgd : (B*A) g d≠0 := by intro hz; apply hT; simp [pairTerm,hdtrace,hz]
  have hdg : (B*A) d g≠0 := by intro hz; apply hT; simp [pairTerm,hdtrace,hz]
  rw [G.cross_eval_row_target hrs hrk hrl hsk hsl hkl d hg,Adr,zero_sub] at hgd
  rw [G.cross_eval_col hrs hrk hrl hsk hsl hkl d,Bdr,zero_add] at hdg
  have Adk := neg_ne_zero.mp (mul_ne_zero_iff.mp hgd).2
  have Bds := (mul_ne_zero_iff.mp hdg).2
  have Bdk := (mul_eq_zero.mp (no_active_prod A B hdIn k)).resolve_left Adk
  have Ads := (mul_eq_zero.mp (no_active_prod A B hdIn s)).resolve_right Bds
  have Bdl : B d l=0 := by
    by_contra hn
    have hpd : (B*A) p d≠0 := by
      rw [P.cross_eval_row_target hkl (Ne.symm hsk) (Ne.symm hrk) (Ne.symm hsl) (Ne.symm hrl) (Ne.symm hrs) d hp,
        Ads,sub_zero]
      exact mul_ne_zero P.Bi Adk
    have hdp : (B*A) d p≠0 := by
      rw [P.cross_eval_col hkl (Ne.symm hsk) (Ne.symm hrk) (Ne.symm hsl) (Ne.symm hrl) (Ne.symm hrs) d,
        Bdk,zero_add]
      exact mul_ne_zero P.Ai hn
    have hT' : pairTerm (B*A) p d≠0 := by simp [pairTerm,hdtrace,hpd,hdp]
    exact P.two_support_overlap_impossible hMin hp hT' (Or.inl Adk) hkl (Ne.symm hsk) (Ne.symm hrk)
      (Ne.symm hrl) (Ne.symm hrs)
  have Adl : A l d=0 := by
    by_contra hn
    have hhd : (B*A) h d≠0 := by
      rw [H.cross_eval_row_target (Ne.symm hrs) hsl hsk hrl hrk (Ne.symm hkl) d hh,Ads,zero_sub]
      exact mul_ne_zero H.Bi (neg_ne_zero.mpr hn)
    have hdh : (B*A) d h≠0 := by
      rw [H.cross_eval_col (Ne.symm hrs) hsl hsk hrl hrk (Ne.symm hkl) d,Bdr,add_zero]
      exact mul_ne_zero H.Ai Bds
    have hT' : pairTerm (B*A) h d≠0 := by simp [pairTerm,hdtrace,hhd,hdh]
    exact H.two_support_overlap_impossible hMin hh hT' (Or.inr Bds) (Ne.symm hrs) hsl hsk hrk (Ne.symm hkl)
  refine ⟨Adk,Bds,?_,?_⟩
  · intro t ht
    rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl t with he|he|he|he
    · exact he.symm ▸ Adr
    · exact he.symm ▸ Ads
    · exact False.elim (ht he)
    · exact he.symm ▸ Adl
  · intro t ht
    rcases four_exhaust hrs (Ne.symm hrk) (Ne.symm hsk) (Ne.symm hrl) (Ne.symm hsl) hkl t with he|he|he|he
    · exact he.symm ▸ Bdr
    · exact False.elim (ht he)
    · exact he.symm ▸ Bdk
    · exact he.symm ▸ Bdl

theorem mandatory_partner [SafeCharFour K] (hMin : MinimumFailure A B)
    (hTrace : AllActiveTraced A B)
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hg : B g l=0) (hh : B h k=0) (hp : B p r=0) :
    ∃ d : J,PureAtom A B d k s ∧ A k d*B d s=3∧∀e≠d,pairTerm (B*A) g e=0 := by
  have ht := hTrace g G.active
  obtain ⟨d,_,hT⟩ := exists_nonzero_pairTerm A B hMin.1 g ht
  have D := G.cycle_partner_shape H P hMin hTrace hrs hrk hrl hsk hsl hkl hg hh hp hT
  have hUnique (e : J) (he : e≠d) : pairTerm (B*A) g e=0 := by
    by_contra hn
    exact he (D.same hMin (G.cycle_partner_shape H P hMin hTrace hrs hrk hrl hsk hsl hkl hg hh hp hn))
  have hSum := gram_pairTerm_sum A B hMin.1 g
  rw [Finset.sum_eq_single d] at hSum
  · have hdtrace : (B*A) d d=0 := by
      rw [Matrix.mul_apply,sum_four_distinct _ hrs hrk hrl hsk hsl hkl,
        D.A_zero r hrk,D.A_zero s hsk,D.B_zero k (Ne.symm hsk),D.A_zero l (Ne.symm hkl)]
      ring
    have he : pairTerm (B*A) g d=(B*A) g g*(A k d*B d s) := by
      unfold pairTerm
      rw [hdtrace,mul_zero,zero_sub,G.cross_eval_col hrs hrk hrl hsk hsl hkl d,
        G.cross_eval_row_target hrs hrk hrl hsk hsl hkl d hg,D.A_zero r hrk,
        D.B_zero r hrs,zero_sub,zero_add,G.trace hrs hrk hrl hsk hsl hkl]
      ring
    rw [he] at hSum
    have eq : (B*A) g g*(A k d*B d s)=(B*A) g g*3 := by linear_combination hSum
    exact ⟨d,D,mul_left_cancel₀ ht eq,hUnique⟩
  · intro e _ he; exact hUnique e he
  · simp

end BlockDonor
end
end SafeSerialFour

#print axioms SafeSerialFour.BlockDonor.mandatory_partner
