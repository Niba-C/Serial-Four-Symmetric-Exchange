import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameContribBase

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
namespace PureSame
variable {g h d f : J}
variable (C : PureSame A B g h d) (T : SameTests A B)
include C T

/-- The common-center pair and any trace-zero contributor at i cannot
give a nonzero principal triple. All feasible row triples either
retain every activity or omit 0 and lack the first factor's rank. -/
theorem two_g_o_triple_zero [SafeCharFour K] (hi : A 1 f*B f 1≠0)
    (ht : (B*A) f f=0) : tripleTerm (B*A) g h f=0 := by
  by_contra hn
  obtain ⟨e,hf⟩:=T.fullOfTriple g h f hn
  have hO : A 0 f*B f 0≠0∨A 2 f*B f 2≠0∨A 3 f*B f 3≠0 := by
    by_contra h
    push_neg at h
    have h0 : B f 0*A 0 f=0:=by simpa [mul_comm] using h.1
    have h2 : B f 2*A 2 f=0:=by simpa [mul_comm] using h.2.1
    have h3 : B f 3*A 3 f=0:=by simpa [mul_comm] using h.2.2
    have hs : B f 1*A 1 f=0 := by
      rw [Matrix.mul_apply,Fin.sum_univ_four,h0,h2,h3] at ht
      simpa using ht
    exact hi (by simpa [mul_comm] using hs)
  rcases tripleTerm_has_paired_rows A B hn with h3|h3|h3|h3
  · apply T.allRetain 0 1 2 3 g h f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,C.active_g⟩
    · exact ⟨0,C.active_h⟩
    · exact ⟨1,hi⟩
  · apply T.allRetain 0 1 3 2 g h f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,C.active_g⟩
    · exact ⟨0,C.active_h⟩
    · exact ⟨1,hi⟩
  · apply T.allRetain 0 2 3 1 g h f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,C.active_g⟩
    · exact ⟨0,C.active_h⟩
    · rcases hO with he|he|he
      · exact ⟨0,he⟩
      · exact ⟨1,he⟩
      · exact ⟨2,he⟩
  · exact h3.1 (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply,C.Ag,C.Ah])

theorem o_at_i_A2_zero [SafeCharFour K] (hi : A 1 f*B f 1≠0) (ht : (B*A) f f=0) :
    A 2 f=0 := by
  by_contra hx2
  let p:=(B*A) g f
  let q:=(B*A) h f
  let r:=(B*A) f g
  let s:=(B*A) f h
  have hpq : p≠q := by
    intro hn
    change (B*A) g f=(B*A) h f at hn
    rw [C.gram_gf,C.gram_hf] at hn
    have he : (C.y-C.y')*A 2 f=0 := by linear_combination hn
    exact mul_ne_zero (sub_ne_zero.mpr C.yd) hx2 he
  have hrs : r≠s := by
    intro hn
    change (B*A) f g=(B*A) f h at hn
    rw [C.gram_fg,C.gram_fh] at hn
    have he : (C.x-C.x')*B f 1=0 := by linear_combination hn
    exact mul_ne_zero (sub_ne_zero.mpr C.xd) (mul_ne_zero_iff.mp hi).2 he
  have hpr : p*r=0 := by
    have he:=T.activePair g f ⟨0,C.active_g⟩ ⟨1,hi⟩
    simp [pairTerm,C.gram_gg,ht,p,r] at he ⊢
    exact he
  have hqs : q*s=0 := by
    have he:=T.activePair h f ⟨0,C.active_h⟩ ⟨1,hi⟩
    simp [pairTerm,C.gram_hh,ht,q,s] at he ⊢
    exact he
  have hZ:=C.two_g_o_triple_zero T hi ht
  have htval : tripleTerm (B*A) g h f= -q*s+p*s+q*r-p*r := by
    unfold tripleTerm
    simp only [C.gram_gg,C.gram_hh,C.gram_gh,C.gram_hg,ht]
    change _ = -q*s+p*s+q*r-p*r
    change _ = -(B*A) h f*(B*A) f h+(B*A) g f*(B*A) f h+
      (B*A) h f*(B*A) f g-(B*A) g f*(B*A) f g
    ring
  rw [htval] at hZ
  by_cases hp : p=0
  · have hq : q≠0:=fun he=>hpq (hp.trans he.symm)
    have hs:= (mul_eq_zero.mp hqs).resolve_left hq
    have hr : r≠0:=fun he=>hrs (he.trans hs.symm)
    simp [hp,hs] at hZ
    exact mul_ne_zero hq hr (mul_eq_zero.mpr hZ)
  · have hr: r=0:=(mul_eq_zero.mp hpr).resolve_left hp
    have hs : s≠0:=fun he=>hrs (hr.trans he.symm)
    have hq : q=0:=(mul_eq_zero.mp hqs).resolve_right hs
    simp [hq,hr] at hZ
    exact mul_ne_zero hp hs (mul_eq_zero.mpr hZ)

theorem o_no_d_cycle [SafeCharFour K] {t : J} {x y : K}
    (At : ∀ i,A i t=(![1,x,0,0] : Fin 4→K) i)
    (Bt : ∀ i,B t i=(![1,0,y,0] : Fin 4→K) i)
    (h3Term : tripleTerm (B*A) t d f≠0)
    (hi : A 1 f*B f 1≠0) (hc : A 0 f=0) (hj : A 2 f=0)
    (hk : A 3 f*B f 3≠0) (hdet : B f 3-C.b*B f 1≠0) : False := by
  obtain ⟨e,hf⟩:=T.fullOfTriple t d f h3Term
  have ht0 : A 0 t*B t 0≠0 := by simp [At,Bt]
  rcases tripleTerm_has_paired_rows A B h3Term with h3|h3|h3|h3
  · have hNo:=T.noLocal (r:=0) (s:=1) (k:=2) (l:=3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h3 hf
    apply hNo 0 1 0 2
    refine ⟨?_,?_,Or.inl ht0⟩
    · change A 0 t*A 1 f-A 0 f*A 1 t≠0
      simp [At,hc,(mul_ne_zero_iff.mp hi).1]
    · change B t 0*B f 1-B t 1*B f 0≠0
      simp [Bt,(mul_ne_zero_iff.mp hi).2]
  · apply T.allRetain 0 1 3 2 t d f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,ht0⟩
    · exact ⟨2,C.active_d⟩
    · exact ⟨1,hi⟩
  · apply T.allRetain 0 2 3 1 t d f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,ht0⟩
    · exact ⟨2,C.active_d⟩
    · exact ⟨2,hk⟩
  · have hNo:=T.noLocal (r:=1) (s:=2) (k:=3) (l:=0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h3 hf
    apply hNo 0 2 1 2
    refine ⟨?_,?_,Or.inr (Or.inr (Or.inl C.active_d))⟩
    · change A 1 d*A 3 f-A 1 f*A 3 d≠0
      simp [C.Ad,C.an,(mul_ne_zero_iff.mp hi).1]
    · change B d 1*B f 3-B d 3*B f 1≠0
      simpa [C.Bd] using hdet

structure OAtI (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : J) (b : K) : Prop where
  A0 : A 0 f=0
  A2 : A 2 f=0
  A3 : b*A 3 f= -A 1 f
  B3 : B f 3=b*B f 1
  A1_ne : A 1 f≠0
  B1_ne : B f 1≠0

theorem o_at_i [SafeCharFour K] (hi : A 1 f*B f 1≠0) (ht : (B*A) f f=0) :
    OAtI A B f C.b := by
  have hj:=C.o_at_i_A2_zero T hi ht
  have hc : A 0 f=0 := by
    have he:=C.cross_eq T ⟨1,hi⟩
    rw [hj,mul_zero,zero_mul] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (mul_ne_zero_iff.mp hi).2)).resolve_left
      (mul_ne_zero C.xn C.x'n)
  have hsum : A 1 f*B f 1+A 3 f*B f 3=0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_four,hc,hj,mul_comm] using ht
  have hk : A 3 f*B f 3≠0 := by
    intro hz
    rw [hz,add_zero] at hsum
    exact hi hsum
  have hd : (B*A) d f=0 := by
    by_contra hn
    have hp:=T.oPair f ht ⟨1,hi⟩ d
    have hfd : (B*A) f d=0 := by
      simp [pairTerm,ht,hn] at hp
      exact hp
    have hg0 : (B*A) g f=0 := by simp [C.gram_gf,hc,hj]
    have hh0 : (B*A) h f=0 := by simp [C.gram_hf,hc,hj]
    have hdet : B f 3-C.b*B f 1≠0 := by
      intro hz
      have he : (A 1 f+C.b*A 3 f)*B f 1=0 := by
        have hz':=sub_eq_zero.mp hz
        linear_combination hsum-A 3 f*hz'
      exact hn ((C.gram_df f).trans ((mul_eq_zero.mp he).resolve_right (mul_ne_zero_iff.mp hi).2))
    have hfg_or_h : (B*A) f g≠0∨(B*A) f h≠0 := by
      by_contra hz
      push_neg at hz
      rw [C.gram_fg] at hz
      rw [C.gram_fh] at hz
      have he : (C.x-C.x')*B f 1=0 := by linear_combination hz.1-hz.2
      exact mul_ne_zero (sub_ne_zero.mpr C.xd) (mul_ne_zero_iff.mp hi).2 he
    rcases hfg_or_h with hfg|hfh
    · have htr : tripleTerm (B*A) g d f≠0 := by
        have he : tripleTerm (B*A) g d f=C.y*(B*A) d f*(B*A) f g := by
          simp [tripleTerm,C.gram_gg,C.gram_gd,C.gram_dg,C.gram_dd,ht,hfd,hg0] <;> ring
        rw [he]
        exact mul_ne_zero (mul_ne_zero C.yn hn) hfg
      exact C.o_no_d_cycle T C.Ag C.Bg htr hi hc hj hk hdet
    · have htr : tripleTerm (B*A) h d f≠0 := by
        have he : tripleTerm (B*A) h d f=C.y'*(B*A) d f*(B*A) f h := by
          simp [tripleTerm,C.gram_hh,C.gram_hd,C.gram_dh,C.gram_dd,ht,hfd,hh0] <;> ring
        rw [he]
        exact mul_ne_zero (mul_ne_zero C.y'n hn) hfh
      exact C.o_no_d_cycle T C.Ah C.Bh htr hi hc hj hk hdet
  rw [C.gram_df] at hd
  have hA3 : C.b*A 3 f= -A 1 f := by linear_combination hd
  have hB3 : B f 3=C.b*B f 1 := by
    have he : A 3 f*(B f 3-C.b*B f 1)=0 := by linear_combination hsum-(B f 1)*hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero_iff.mp hk).1)
  exact ⟨hc,hj,hA3,hB3,(mul_ne_zero_iff.mp hi).1,(mul_ne_zero_iff.mp hi).2⟩

end PureSame
end
end SafeSerialFour

#print axioms SafeSerialFour.PureSame.two_g_o_triple_zero
#print axioms SafeSerialFour.PureSame.o_at_i
