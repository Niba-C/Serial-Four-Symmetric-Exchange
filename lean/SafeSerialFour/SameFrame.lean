import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameTests

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Actual normalized shape of two donors retaining a common center
0 on a paired triple omitting row 3, with the third donor centered
at 3. The donor scales are nonzero and do not enter the identity. -/
structure SameFrame (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h d : J) where
  x : K
  x' : K
  y : K
  y' : K
  u : K
  u' : K
  v : K
  v' : K
  a : K
  b : K
  xd : x≠x'
  yd : y≠y'
  an : a≠0
  bn : b≠0
  Ag : ∀ i,A i g=(![1,x,0,u] : Fin 4→K) i
  Ah : ∀ i,A i h=(![1,x',0,u'] : Fin 4→K) i
  Ad : ∀ i,A i d=(![0,0,1,a] : Fin 4→K) i
  Bg : ∀ i,B g i=(![1,0,y,v] : Fin 4→K) i
  Bh : ∀ i,B h i=(![1,0,y',v'] : Fin 4→K) i
  Bd : ∀ i,B d i=(![0,1,0,b] : Fin 4→K) i

namespace SameFrame
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable {g h d e : J}
variable (C : SameFrame A B g h d) (T : SameTests A B)
include C

theorem gcenter : A 0 g*B g 0≠0 := by simp [C.Ag,C.Bg]
theorem hcenter : A 0 h*B h 0≠0 := by simp [C.Ah,C.Bh]
theorem dcenter : A 3 d*B d 3≠0 := by simp [C.Ad,C.Bd,C.an,C.bn]

theorem trace_g : (B*A) g g = 1+C.u*C.v := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Bg,mul_comm]
theorem trace_h : (B*A) h h = 1+C.u'*C.v' := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Bh,mul_comm]
theorem trace_d : (B*A) d d = C.a*C.b := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ad,C.Bd,mul_comm]
theorem cross_gh : (B*A) g h = 1+C.v*C.u' := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Bg]
theorem cross_hg : (B*A) h g = 1+C.v'*C.u := by
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Bh]

include T in theorem equal_extra [SafeCharFour K] (hf : PairedFull A B g h d e) :
    C.u=C.u' ∧ C.v=C.v' := by
  have H := T.activePair g h ⟨0,C.gcenter⟩ ⟨0,C.hcenter⟩
  unfold pairTerm at H
  rw [C.trace_g,C.trace_h,C.cross_gh,C.cross_hg] at H
  have he : (C.u-C.u')*(C.v-C.v')=0 := by linear_combination H
  have hAct {i j : Fin 4} (hi : i=0) (hj : j=3) :
      ∀ z : Fin 3,∃ k : Fin 3,
      A ((![i,(2:Fin 4),j] : Fin 3→Fin 4) k) ((![g,h,d] : Fin 3→J) z)*
        B ((![g,h,d] : Fin 3→J) z) ((![i,(2:Fin 4),j] : Fin 3→Fin 4) k)≠0 := by
    subst i
    subst j
    intro z
    fin_cases z
    · exact ⟨0,C.gcenter⟩
    · exact ⟨0,C.hcenter⟩
    · exact ⟨2,C.dcenter⟩
  have hu : C.u=C.u' := by
    by_contra hn
    have hv : C.v=C.v' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))
    have ha : (A.submatrix ![0,2,3] ![g,h,d]).det≠0 := by
      have hh : (A.submatrix ![0,2,3] ![g,h,d]).det=C.u-C.u' := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ag,C.Ah,C.Ad] <;> ring
      rw [hh]
      exact sub_ne_zero.mpr hn
    have hb : (B.submatrix ![g,h,d] ![0,2,3]).det≠0 := by
      have hh : (B.submatrix ![g,h,d] ![0,2,3]).det=C.b*(C.y'-C.y) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bg,C.Bh,C.Bd,hv]
        ring
      rw [hh]
      exact mul_ne_zero C.bn (sub_ne_zero.mpr C.yd.symm)
    exact T.allRetain 0 2 3 1 g h d e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨ha,hb⟩ hf (hAct rfl rfl)
  have hv : C.v=C.v' := by
    by_contra hn
    have ha : (A.submatrix ![0,1,3] ![g,h,d]).det≠0 := by
      have hh : (A.submatrix ![0,1,3] ![g,h,d]).det=C.a*(C.x'-C.x) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ag,C.Ah,C.Ad,hu]
        ring
      rw [hh]
      exact mul_ne_zero C.an (sub_ne_zero.mpr C.xd.symm)
    have hb : (B.submatrix ![g,h,d] ![0,1,3]).det≠0 := by
      have hh : (B.submatrix ![g,h,d] ![0,1,3]).det=C.v-C.v' := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bg,C.Bh,C.Bd] <;> ring
      rw [hh]
      exact sub_ne_zero.mpr hn
    apply T.allRetain 0 1 3 2 g h d e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨ha,hb⟩ hf
    intro z
    fin_cases z
    · exact ⟨0,C.gcenter⟩
    · exact ⟨0,C.hcenter⟩
    · exact ⟨2,C.dcenter⟩
  exact ⟨hu,hv⟩

theorem zero_trace_case (hu : C.u=C.u') (hv : C.v=C.v') (ht : 1+C.u*C.v=0) :
    tripleTerm (B*A) g h d=0 := by
  have hg : (B*A) g g=0 := by rw [C.trace_g,ht]
  have hh : (B*A) h h=0 := by rw [C.trace_h,←hu,←hv,ht]
  have hgh : (B*A) g h=0 := by rw [C.cross_gh,←hu,mul_comm C.v,ht]
  have hhg : (B*A) h g=0 := by rw [C.cross_hg,←hv,mul_comm C.v,ht]
  simp [tripleTerm,hg,hh,hgh,hhg]

include T in theorem n2_case [SafeCharFour K] (hu : C.u=C.u') (hv : C.v=C.v')
    (hun : C.u≠0) (hvn : C.v≠0) (ht : 1+C.u*C.v≠0) : False := by
  have h3 : A 3 g*B g 3≠0 := by simp [C.Ag,C.Bg,hun,hvn]
  obtain ⟨p,H⟩:=T.partner g 0 3 (by decide) (by rw [C.trace_g]; exact ht)
    C.gcenter h3
  obtain ⟨i,j,hij,hi0,hi3,hj0,hj3,hAg,hBg,hAj,hBj,hAp,hBp,hAp0,hBp0,hall⟩:=H.witness
  have hi : i=(1:Fin 4) := by
    fin_cases i
    · exact False.elim (hi0 rfl)
    · rfl
    · exfalso; simpa [C.Ag] using hAg
    · exact False.elim (hi3 rfl)
  subst i
  have hj : j=(2:Fin 4) := by
    fin_cases j
    · exact False.elim (hj0 rfl)
    · exact False.elim (hij rfl)
    · rfl
    · exact False.elim (hj3 rfl)
  subst j
  have hx : C.x≠0 := by simpa [C.Ag] using hAg
  have hy : C.y≠0 := by simpa [C.Bg] using hBj
  have ha0:=hAp0 0 (by decide)
  have ha1:=hAp0 1 (by decide)
  have ha3:=hAp0 3 (by decide)
  have hb0:=hBp0 0 (by decide)
  have hb2:=hBp0 2 (by decide)
  have hb3:=hBp0 3 (by decide)
  have hfullA : (A.submatrix id ![g,d,p,h]).det≠0 := by
    have he : (A.submatrix id ![g,d,p,h]).det=
        -A 2 p*C.a*(C.x'-C.x) := by
      rw [det_four]
      simp [Matrix.submatrix_apply,C.Ag,C.Ah,C.Ad,ha0,ha1,ha3,hu]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hAp) C.an) (sub_ne_zero.mpr C.xd.symm)
  have hfullB : (B.submatrix ![g,d,p,h] id).det≠0 := by
    have he : (B.submatrix ![g,d,p,h] id).det=
        B p 1*C.b*(C.y'-C.y) := by
      rw [det_four]
      simp [Matrix.submatrix_apply,C.Bg,C.Bh,C.Bd,hb0,hb2,hb3,hv]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hBp C.bn) (sub_ne_zero.mpr C.yd.symm)
  have hr : (framePair A B g d).Reach 2 3 := by
    refine ⟨?_,Or.inr (Or.inr C.dcenter)⟩
    change (A 2 g*A 3 d-A 2 d*A 3 g)*
      (B g 2*B d 3-B g 3*B d 2)≠0
    simp [C.Ag,C.Ad,C.Bg,C.Bd,hun,hy,C.bn]
  have ha : (A.submatrix ![2,3,1] ![g,d,p]).det≠0 := by
    have he : (A.submatrix ![2,3,1] ![g,d,p]).det= - A 2 p*C.a*C.x := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.Ag,C.Ad,ha1,ha3] <;> ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hAp) C.an) hx
  have hb : (B.submatrix ![g,d,p] ![2,3,1]).det≠0 := by
    have he : (B.submatrix ![g,d,p] ![2,3,1]).det=C.y*C.b*B p 1 := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.Bg,C.Bd,hb2,hb3] <;> ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hy C.bn) hBp
  exact T.forbids_chain (r:=2) (s:=3) (k:=1) (l:=0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hr ⟨ha,hb⟩ ⟨hfullA,hfullB⟩

end SameFrame
end
end SafeSerialFour

#print axioms SafeSerialFour.SameFrame.equal_extra
#print axioms SafeSerialFour.SameFrame.zero_trace_case
#print axioms SafeSerialFour.SameFrame.n2_case
