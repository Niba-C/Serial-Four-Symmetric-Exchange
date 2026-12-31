import SafeSerialFour.SafeCharFour
import SafeSerialFour.SamePureReduce

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

/-- Test-scale transported senior obstruction for a pure opposite
partner with a nonzero Gram pair. -/
def NoSecondPure (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ g h, pairTerm (B*A) g h≠0 →
    (∀ i j,A i h≠0→A j h≠0→i=j) →
    (∀ i j,B h i≠0→B h j≠0→i=j) →
    ∀ i j, ¬(framePair A B g h).Reach i j

theorem scaled_noSecondPure [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hM : MinimumFailure A B) (w : TestScale J K) :
    NoSecondPure (testA w A) (testB w B) := by
  intro g h hp ha hb i j hr
  have hp' : pairTerm (B*A) g h≠0 :=
    fun hz=>hp ((test_pairZero w A B g h).mpr hz)
  exact no_reach_second_pure A B hM hp'
    (fun i j hi hj=>ha i j ((testA_ne w A i h).mpr hi) ((testA_ne w A j h).mpr hj))
    (fun i j hi hj=>hb i j ((testB_ne w B h i).mpr hi) ((testB_ne w B h j).mpr hj))
    i j ((testReach w A B g h i j).mp hr)

/-- Common-center frame after the omitted entries have both been shown
zero. All displayed coordinates are actual test-scale coordinates. -/
structure PureSame (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h d : J) where
  x : K
  x' : K
  y : K
  y' : K
  a : K
  b : K
  xd : x≠x'
  yd : y≠y'
  an : a≠0
  bn : b≠0
  xy : x*y=a*b
  xy' : x'*y'=a*b
  Ag : ∀ i,A i g=(![1,x,0,0] : Fin 4→K) i
  Ah : ∀ i,A i h=(![1,x',0,0] : Fin 4→K) i
  Ad : ∀ i,A i d=(![0,0,1,a] : Fin 4→K) i
  Bg : ∀ i,B g i=(![1,0,y,0] : Fin 4→K) i
  Bh : ∀ i,B h i=(![1,0,y',0] : Fin 4→K) i
  Bd : ∀ i,B d i=(![0,1,0,b] : Fin 4→K) i

namespace SameFrame
variable {g h d : J}
variable (C : SameFrame A B g h d) (T : SameTests A B)

include T in
/-- The normalized N1 frame with no omitted-coordinate entries. -/
noncomputable def toPure (hu : C.u=0) (hu' : C.u'=0) (hv : C.v=0) (hv' : C.v'=0) :
    PureSame A B g h d := by
  have hxy : C.x*C.y=C.a*C.b := by
    have he:=C.first_trace_relation T hv
    rw [hu,mul_zero,add_zero] at he
    simpa [mul_comm] using he
  have hxy' : C.x'*C.y'=C.a*C.b := by
    have he:=C.second_trace_relation T hv'
    rw [hu',mul_zero,add_zero] at he
    simpa [mul_comm] using he
  exact ⟨C.x,C.x',C.y,C.y',C.a,C.b,C.xd,C.yd,C.an,C.bn,hxy,hxy',
    by simpa [hu] using C.Ag,by simpa [hu'] using C.Ah,C.Ad,
    by simpa [hv] using C.Bg,by simpa [hv'] using C.Bh,C.Bd⟩
end SameFrame

namespace PureSame
variable {g h d f : J}
variable (C : PureSame A B g h d) (T : SameTests A B)
include C

def kap : K := C.a*C.b
theorem kap_ne : C.kap≠0 := mul_ne_zero C.an C.bn
theorem xyn : C.x*C.y≠0 := by rw [C.xy]; exact C.kap_ne
theorem xy'n : C.x'*C.y'≠0 := by rw [C.xy']; exact C.kap_ne
theorem xn : C.x≠0 := (mul_ne_zero_iff.mp C.xyn).1
theorem x'n : C.x'≠0 := (mul_ne_zero_iff.mp C.xy'n).1
theorem yn : C.y≠0 := (mul_ne_zero_iff.mp C.xyn).2
theorem y'n : C.y'≠0 := (mul_ne_zero_iff.mp C.xy'n).2

theorem active_g : A 0 g*B g 0≠0 := by simp [C.Ag,C.Bg]
theorem active_h : A 0 h*B h 0≠0 := by simp [C.Ah,C.Bh]
theorem active_d : A 3 d*B d 3≠0 := by simp [C.Ad,C.Bd,C.an,C.bn]

theorem gram_gg : (B*A) g g=1 := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Bg]
theorem gram_hh : (B*A) h h=1 := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Bh]
theorem gram_dd : (B*A) d d=C.kap := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ad,C.Bd,kap,mul_comm]
theorem gram_gh : (B*A) g h=1 := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Bg]
theorem gram_hg : (B*A) h g=1 := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Bh]
theorem gram_gd : (B*A) g d=C.y := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ad,C.Bg]
theorem gram_dg : (B*A) d g=C.x := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Bd]
theorem gram_hd : (B*A) h d=C.y' := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ad,C.Bh]
theorem gram_dh : (B*A) d h=C.x' := by simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Bd]

theorem gram_gf (f : J) : (B*A) g f=A 0 f+C.y*A 2 f := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Bg]
theorem gram_hf (f : J) : (B*A) h f=A 0 f+C.y'*A 2 f := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Bh]
theorem gram_fg (f : J) : (B*A) f g=B f 0+C.x*B f 1 := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,mul_comm]
theorem gram_fh (f : J) : (B*A) f h=B f 0+C.x'*B f 1 := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,mul_comm]
theorem gram_df (f : J) : (B*A) d f=A 1 f+C.b*A 3 f := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Bd]
theorem gram_fd (f : J) : (B*A) f d=B f 2+C.a*B f 3 := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ad,mul_comm]

include T in theorem eqs (hf : ∃i,A i f*B f i≠0) :
    (B*A) f f=(A 0 f+C.y*A 2 f)*(B f 0+C.x*B f 1) ∧
    (B*A) f f=(A 0 f+C.y'*A 2 f)*(B f 0+C.x'*B f 1) ∧
    C.kap*(B*A) f f=(A 1 f+C.b*A 3 f)*(B f 2+C.a*B f 3) := by
  have hg:=T.activePair g f ⟨0,C.active_g⟩ hf
  have hh:=T.activePair h f ⟨0,C.active_h⟩ hf
  have hd:=T.activePair d f ⟨3,C.active_d⟩ hf
  unfold pairTerm at hg hh hd
  rw [C.gram_gg,C.gram_gf,C.gram_fg,one_mul] at hg
  rw [C.gram_hh,C.gram_hf,C.gram_fh,one_mul] at hh
  rw [C.gram_dd,C.gram_df,C.gram_fd] at hd
  exact ⟨sub_eq_zero.mp hg,sub_eq_zero.mp hh,sub_eq_zero.mp hd⟩

include T in theorem cross_eq (hf : ∃i,A i f*B f i≠0) :
    C.x*C.x'*A 0 f*B f 1=C.kap*A 2 f*B f 0 := by
  obtain ⟨h1,h2,_⟩:=C.eqs T hf
  have hxy : C.x*C.y=C.kap:=C.xy
  have hxy' : C.x'*C.y'=C.kap:=C.xy'
  have he : (C.x-C.x')*(C.x*C.x'*A 0 f*B f 1-C.kap*A 2 f*B f 0)=0 := by
    linear_combination C.x*C.x'*(h2-h1) +
      (A 2 f*B f 0)*(C.x*hxy'-C.x'*hxy) +
      C.x*C.x'*A 2 f*B f 1*(hxy'-hxy)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr C.xd))

include T in
/-- Every nonzero-trace contributor at row 1 retains only that activity.
Two active rows would have the genuine opposite-partner shape. -/
theorem nonzero_at_i_single [SafeCharFour K]
    (P : NoSecondPure A B) (hi : A 1 f*B f 1≠0) (ht : (B*A) f f≠0) :
    A 0 f*B f 0=0 ∧ A 2 f*B f 2=0 ∧ A 3 f*B f 3=0 := by
  have he:=C.cross_eq T ⟨1,hi⟩
  have hxi : A 1 f≠0 := (mul_ne_zero_iff.mp hi).1
  have hyi : B f 1≠0 := (mul_ne_zero_iff.mp hi).2
  have h0 : A 0 f*B f 0=0 := by
    by_contra hn
    obtain ⟨hx0,hy0⟩:=mul_ne_zero_iff.mp hn
    have hx2 : A 2 f≠0 := by
      intro hz
      rw [hz,mul_zero,zero_mul] at he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero C.xn C.x'n) hx0) hyi he
    obtain ⟨p,H⟩:=T.partner f 1 0 (by decide) ht hi hn
    obtain ⟨r,s,hrs,hr1,hr0,hs1,hs0,hrA,hrB,hsA,hsB,hpA,hpB,hpAz,hpBz,hall⟩:=H.witness
    have hs : s=3 := by
      fin_cases s
      · exact False.elim (hs0 rfl)
      · exact False.elim (hs1 rfl)
      · exact False.elim (hx2 hsA)
      · rfl
    subst s
    have hr : r=2 := by
      fin_cases r
      · exact False.elim (hr0 rfl)
      · exact False.elim (hr1 rfl)
      · rfl
      · exact False.elim (hrs rfl)
    subst r
    have hb : (B*A) d p≠0 := by
      rw [C.gram_df]
      simp [hpAz 1 (by decide),C.bn,hpA]
    have ha : (B*A) p d≠0 := by
      rw [C.gram_fd]
      simp [hpBz 3 (by decide),hpB]
    have tp : (B*A) p p=0 := by
      simp [Matrix.mul_apply,Fin.sum_univ_four,hpAz 0 (by decide),hpAz 1 (by decide),
        hpAz 2 (by decide),hpBz 3 (by decide)]
    have hPair : pairTerm (B*A) d p≠0 := by
      simp [pairTerm,tp,hb,ha]
    have hReach : (framePair A B d p).Reach 2 3 := by
      refine ⟨?_,Or.inr (Or.inl C.active_d)⟩
      change (A 2 d*A 3 p-A 2 p*A 3 d)*
        (B d 2*B p 3-B d 3*B p 2)≠0
      simp [C.Ad,C.Bd,hpAz 2 (by decide),hpBz 3 (by decide),hpA,hpB,C.bn]
    exact P d p hPair
      (fun i j hi hj=>by
        have h1 : i=3 := by_contra fun hn=>hi (hpAz i hn)
        have h2 : j=3 := by_contra fun hn=>hj (hpAz j hn)
        exact h1.trans h2.symm)
      (fun i j hi hj=>by
        have h1 : i=2 := by_contra fun hn=>hi (hpBz i hn)
        have h2 : j=2 := by_contra fun hn=>hj (hpBz j hn)
        exact h1.trans h2.symm) 2 3 hReach
  have h2 : A 2 f*B f 2=0 := by
    by_contra hn
    have hx2 : A 2 f≠0 := (mul_ne_zero_iff.mp hn).1
    obtain ⟨p,H⟩:=T.partner f 1 2 (by decide) ht hi hn
    obtain ⟨r,s,hrs,hr1,hr2,hs1,hs2,hrA,hrB,hsA,hsB,_,_,_,_,hall⟩:=H.witness
    have h0' : A 0 f≠0∨B f 0≠0 := by
      rcases hall 0 with h|h|h|h
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact Or.inl (h ▸ hrA)
      · exact Or.inr (h ▸ hsB)
    rcases mul_eq_zero.mp h0 with hx0|hy0
    · have hy0 : B f 0=0 := by
        rw [hx0,mul_zero,zero_mul] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero C.kap_ne hx2)
      exact h0'.elim (fun h=>h hx0) (fun h=>h hy0)
    · have hx0 : A 0 f=0 := by
        rw [hy0,mul_zero] at he
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hyi)).resolve_left
          (mul_ne_zero C.xn C.x'n)
      exact h0'.elim (fun h=>h hx0) (fun h=>h hy0)
  have h3 : A 3 f*B f 3=0 := by
    by_contra hn
    obtain ⟨p,H⟩:=T.partner f 1 3 (by decide) ht hi hn
    obtain ⟨r,s,hrs,hr1,hr3,hs1,hs3,hrA,hrB,hsA,hsB,_,_,_,_,hall⟩:=H.witness
    have hx0 : A 0 f=0 := by
      rcases mul_eq_zero.mp h0 with hx0|hy0
      · exact hx0
      · rw [hy0,mul_zero] at he
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hyi)).resolve_left
          (mul_ne_zero C.xn C.x'n)
    have hs : s=0 := by
      fin_cases s
      · rfl
      · exact False.elim (hs1 rfl)
      · exfalso
        have hr : r=0 := by
          fin_cases r
          · rfl
          · exact False.elim (hr1 rfl)
          · exact False.elim (hrs rfl)
          · exact False.elim (hr3 rfl)
        exact hrA (hr.symm ▸ hx0)
      · exact False.elim (hs3 rfl)
    subst s
    have hr : r=2 := by
      fin_cases r
      · exact False.elim (hrs rfl)
      · exact False.elim (hr1 rfl)
      · rfl
      · exact False.elim (hr3 rfl)
    subst r
    rw [hx0,mul_zero,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero C.kap_ne hrA) hsB he.symm
  exact ⟨h0,h2,h3⟩

/-- Literal N_i shape, with all zero coordinates and exact products. -/
structure NAtI (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : J) (kap a b : K) : Prop where
  A0 : A 0 f=0
  A1 : A 1 f=kap*A 2 f
  A3 : A 3 f=0
  B0 : B f 0=0
  B2 : B f 2=0
  B3 : B f 3=b*B f 1
  A2_ne : A 2 f≠0
  B1_ne : B f 1≠0

include T in theorem n_at_i [SafeCharFour K] (P : NoSecondPure A B)
    (hi : A 1 f*B f 1≠0) (ht : (B*A) f f≠0) :
    NAtI A B f C.kap C.a C.b := by
  obtain ⟨h0,h2,h3⟩:=C.nonzero_at_i_single T P hi ht
  obtain ⟨e1,e2,e3⟩:=C.eqs T ⟨1,hi⟩
  have ec:=C.cross_eq T ⟨1,hi⟩
  have hyi : B f 1≠0 := (mul_ne_zero_iff.mp hi).2
  have hxi : A 1 f≠0 := (mul_ne_zero_iff.mp hi).1
  have ht' : (B*A) f f=A 1 f*B f 1 := by
    have h0' : B f 0*A 0 f=0:=by simpa [mul_comm] using h0
    have h2' : B f 2*A 2 f=0:=by simpa [mul_comm] using h2
    have h3' : B f 3*A 3 f=0:=by simpa [mul_comm] using h3
    rw [Matrix.mul_apply,Fin.sum_univ_four,h0',h2',h3']
    simp [mul_comm]
  have hx0 : A 0 f=0 := by
    rcases mul_eq_zero.mp h0 with hx0|hy0
    · exact hx0
    · rw [hy0,mul_zero] at ec
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ec).resolve_right hyi)).resolve_left
        (mul_ne_zero C.xn C.x'n)
  have hx2 : A 2 f≠0 := by
    intro hz
    rw [hx0,hz,mul_zero,add_zero,zero_mul] at e1
    exact ht e1
  have hy0 : B f 0=0 := by
    rw [hx0,mul_zero,zero_mul] at ec
    exact (mul_eq_zero.mp ec.symm).resolve_left (mul_ne_zero C.kap_ne hx2)
  have hy2 : B f 2=0 := (mul_eq_zero.mp h2).resolve_left hx2
  have hx1 : A 1 f=C.kap*A 2 f := by
    rw [ht',hx0,hy0,zero_add,zero_add] at e1
    apply mul_right_cancel₀ hyi
    have hxy : C.x*C.y=C.kap:=C.xy
    linear_combination e1+(A 2 f*B f 1)*hxy
  have hy3 : B f 3≠0 := by
    intro hz
    have hz' : C.kap*(B*A) f f=0 := by simpa [hy2,hz] using e3
    exact mul_ne_zero C.kap_ne ht hz'
  have hx3 : A 3 f=0 := (mul_eq_zero.mp h3).resolve_right hy3
  have hy3' : B f 3=C.b*B f 1 := by
    rw [ht',hy2,hx3,mul_zero,add_zero,zero_add] at e3
    have he : A 1 f*C.a*(B f 3-C.b*B f 1)=0 := by
      unfold kap at e3
      linear_combination -e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hxi C.an))
  exact ⟨hx0,hx1,hx3,hy0,hy2,hy3',hx2,hyi⟩

end PureSame
end
end SafeSerialFour

#print axioms SafeSerialFour.scaled_noSecondPure
#print axioms SafeSerialFour.PureSame.cross_eq
#print axioms SafeSerialFour.PureSame.nonzero_at_i_single
#print axioms SafeSerialFour.PureSame.n_at_i
