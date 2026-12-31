import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameFrame

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem full_cycle_last [SafeCharFour K] {g h d e : J}
    (hf : PairedFull A B g h d e) : PairedFull A B g d e h := by
  obtain ⟨p,p0,p1,p2,p3⟩:=PairData.exists_perm_four 0 2 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [p0,p1,p2,p3] using pairedFull_permute_labels hf p

theorem full_cycle_all [SafeCharFour K] {g h d e : J}
    (hf : PairedFull A B g h d e) : PairedFull A B h d e g := by
  obtain ⟨p,p0,p1,p2,p3⟩:=PairData.exists_perm_four 1 2 3 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [p0,p1,p2,p3] using pairedFull_permute_labels hf p

namespace SameFrame
variable {g h d e : J}
variable (C : SameFrame A B g h d) (T : SameTests A B)
include T

theorem first_trace_relation (hv : C.v=0) :
    C.y*(C.x+C.b*C.u)=C.a*C.b := by
  have hp:=T.activePair g d ⟨0,C.gcenter⟩ ⟨3,C.dcenter⟩
  unfold pairTerm at hp
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ag,C.Ad,C.Bg,C.Bd,hv] at hp
  linear_combination -hp

theorem second_trace_relation (hv : C.v'=0) :
    C.y'*(C.x'+C.b*C.u')=C.a*C.b := by
  have hp:=T.activePair h d ⟨0,C.hcenter⟩ ⟨3,C.dcenter⟩
  unfold pairTerm at hp
  simp [Matrix.mul_apply,Fin.sum_univ_four,C.Ah,C.Ad,C.Bh,C.Bd,hv] at hp
  linear_combination -hp

/-- Eliminate the omitted A-entry if both omitted B-entries vanish.
Every step is a paired triple inside the given literal full endpoint;
no inverse-coordinate assumption is needed. -/
theorem pureN_extra_zero [SafeCharFour K] (hf : PairedFull A B g h d e)
    (hu : C.u=C.u') (hv : C.v=0) (hv' : C.v'=0) :
    C.u=0 := by
  let X : Fin 4→K:=fun i=>A i e
  let Y : Fin 4→K:=fun i=>B e i
  let qa:=X 3-C.u*X 0-C.a*X 2
  let qb:=Y 3-C.b*Y 1
  have hqa : qa≠0 := by
    have ha : (A.submatrix id ![g,h,d,e]).det=(C.x'-C.x)*qa := by
      rw [det_four]
      simp [Matrix.submatrix_apply,C.Ag,C.Ah,C.Ad,qa,X,←hu] <;> ring
    intro hz
    exact hf.1 (by rw [ha,hz,mul_zero])
  have hqb : qb≠0 := by
    have hb : (B.submatrix ![g,h,d,e] id).det= -(C.y'-C.y)*qb := by
      rw [det_four]
      simp [Matrix.submatrix_apply,C.Bg,C.Bh,C.Bd,qb,Y,hv,hv'] <;> ring
    intro hz
    exact hf.2 (by rw [hb,hz,mul_zero])
  have hgFull : PairedFull A B g d e h := full_cycle_last hf
  have hhFull : PairedFull A B h d e g := full_cycle_all hf
  have hgR : (framePair A B g d).Reach 0 3 := by
    refine ⟨?_,Or.inl (Or.inl C.gcenter)⟩
    change (A 0 g*A 3 d-A 0 d*A 3 g)*
      (B g 0*B d 3-B g 3*B d 0)≠0
    simp [C.Ag,C.Ad,C.Bg,C.Bd,C.an,C.bn]
  have hhR : (framePair A B h d).Reach 0 3 := by
    refine ⟨?_,Or.inl (Or.inl C.hcenter)⟩
    change (A 0 h*A 3 d-A 0 d*A 3 h)*
      (B h 0*B d 3-B h 3*B d 0)≠0
    simp [C.Ah,C.Ad,C.Bh,C.Bd,C.an,C.bn]
  have hi : X 1=C.x*X 0 := by
    by_contra hn
    have ha : (A.submatrix ![0,3,1] ![g,d,e]).det≠0 := by
      have he : (A.submatrix ![0,3,1] ![g,d,e]).det=C.a*(X 1-C.x*X 0) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ag,C.Ad,X] <;> ring
      rw [he]
      exact mul_ne_zero C.an (sub_ne_zero.mpr hn)
    have hb : (B.submatrix ![g,d,e] ![0,3,1]).det≠0 := by
      have he : (B.submatrix ![g,d,e] ![0,3,1]).det= -qb := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bg,C.Bd,qb,Y,hv] <;> ring
      rw [he]
      exact neg_ne_zero.mpr hqb
    exact T.forbids_chain (r:=0) (s:=3) (k:=1) (l:=2) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hgR ⟨ha,hb⟩ hgFull
  have hi' : X 1=C.x'*X 0 := by
    by_contra hn
    have ha : (A.submatrix ![0,3,1] ![h,d,e]).det≠0 := by
      have he : (A.submatrix ![0,3,1] ![h,d,e]).det=C.a*(X 1-C.x'*X 0) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ah,C.Ad,X] <;> ring
      rw [he]
      exact mul_ne_zero C.an (sub_ne_zero.mpr hn)
    have hb : (B.submatrix ![h,d,e] ![0,3,1]).det≠0 := by
      have he : (B.submatrix ![h,d,e] ![0,3,1]).det= -qb := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bh,C.Bd,qb,Y,hv'] <;> ring
      rw [he]
      exact neg_ne_zero.mpr hqb
    exact T.forbids_chain (r:=0) (s:=3) (k:=1) (l:=2) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hhR ⟨ha,hb⟩ hhFull
  have hc : X 0=0 := by
    have hh : (C.x-C.x')*X 0=0 := by linear_combination hi'-hi
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr C.xd)
  have hi0 : X 1=0 := by rw [hi,hc,mul_zero]
  have hj : Y 2=C.y*Y 0 := by
    by_contra hn
    have ha : (A.submatrix ![0,3,2] ![g,d,e]).det≠0 := by
      have he : (A.submatrix ![0,3,2] ![g,d,e]).det= -qa := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ag,C.Ad,qa,X] <;> ring
      rw [he]
      exact neg_ne_zero.mpr hqa
    have hb : (B.submatrix ![g,d,e] ![0,3,2]).det≠0 := by
      have he : (B.submatrix ![g,d,e] ![0,3,2]).det=C.b*(Y 2-C.y*Y 0) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bg,C.Bd,Y,hv] <;> ring
      rw [he]
      exact mul_ne_zero C.bn (sub_ne_zero.mpr hn)
    exact T.forbids_chain (r:=0) (s:=3) (k:=2) (l:=1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hgR ⟨ha,hb⟩ hgFull
  have hj' : Y 2=C.y'*Y 0 := by
    by_contra hn
    have ha : (A.submatrix ![0,3,2] ![h,d,e]).det≠0 := by
      have he : (A.submatrix ![0,3,2] ![h,d,e]).det= -qa := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ah,C.Ad,qa,X,←hu] <;> ring
      rw [he]
      exact neg_ne_zero.mpr hqa
    have hb : (B.submatrix ![h,d,e] ![0,3,2]).det≠0 := by
      have he : (B.submatrix ![h,d,e] ![0,3,2]).det=C.b*(Y 2-C.y'*Y 0) := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bh,C.Bd,Y,hv'] <;> ring
      rw [he]
      exact mul_ne_zero C.bn (sub_ne_zero.mpr hn)
    exact T.forbids_chain (r:=0) (s:=3) (k:=2) (l:=1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hhR ⟨ha,hb⟩ hhFull
  have hc' : Y 0=0 := by
    have he : (C.y-C.y')*Y 0=0 := by linear_combination hj'-hj
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr C.yd)
  have hj0 : Y 2=0 := by rw [hj,hc',mul_zero]
  have hgRel:=C.first_trace_relation T hv
  have hhRel:=C.second_trace_relation T hv'
  have hy : C.y≠0 := by
    intro h
    rw [h,zero_mul] at hgRel
    exact mul_ne_zero C.an C.bn hgRel.symm
  have hy' : C.y'≠0 := by
    intro h
    rw [h,zero_mul] at hhRel
    exact mul_ne_zero C.an C.bn hhRel.symm
  by_contra hun
  by_cases hx : C.x=0
  · have hx' : C.x'≠0 := by intro hz; exact C.xd (hx.trans hz.symm)
    have hr : (framePair A B h d).Reach 2 3 := by
      refine ⟨?_,Or.inr (Or.inr C.dcenter)⟩
      change (A 2 h*A 3 d-A 2 d*A 3 h)*
        (B h 2*B d 3-B h 3*B d 2)≠0
      simp [C.Ah,C.Ad,C.Bh,C.Bd,←hu,hun,hy',C.bn]
    have ha : (A.submatrix ![2,3,1] ![h,d,e]).det≠0 := by
      have he : (A.submatrix ![2,3,1] ![h,d,e]).det=C.x'*qa := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ah,C.Ad,qa,X,←hu,hc,hi0] <;> ring
      rw [he]
      exact mul_ne_zero hx' hqa
    have hb : (B.submatrix ![h,d,e] ![2,3,1]).det≠0 := by
      have he : (B.submatrix ![h,d,e] ![2,3,1]).det= -C.y'*qb := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bh,C.Bd,qb,Y,hv',hj0] <;> ring
      rw [he]
      exact mul_ne_zero (neg_ne_zero.mpr hy') hqb
    exact T.forbids_chain (r:=2) (s:=3) (k:=1) (l:=0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hr ⟨ha,hb⟩ hhFull
  · have hr : (framePair A B g d).Reach 2 3 := by
      refine ⟨?_,Or.inr (Or.inr C.dcenter)⟩
      change (A 2 g*A 3 d-A 2 d*A 3 g)*
        (B g 2*B d 3-B g 3*B d 2)≠0
      simp [C.Ag,C.Ad,C.Bg,C.Bd,hun,hy,C.bn]
    have ha : (A.submatrix ![2,3,1] ![g,d,e]).det≠0 := by
      have he : (A.submatrix ![2,3,1] ![g,d,e]).det=C.x*qa := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Ag,C.Ad,qa,X,hc,hi0] <;> ring
      rw [he]
      exact mul_ne_zero hx hqa
    have hb : (B.submatrix ![g,d,e] ![2,3,1]).det≠0 := by
      have he : (B.submatrix ![g,d,e] ![2,3,1]).det= -C.y*qb := by
        rw [Matrix.det_fin_three]
        simp [Matrix.submatrix_apply,C.Bg,C.Bd,qb,Y,hv,hj0] <;> ring
      rw [he]
      exact mul_ne_zero (neg_ne_zero.mpr hy) hqb
    exact T.forbids_chain (r:=2) (s:=3) (k:=1) (l:=0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hr ⟨ha,hb⟩ hgFull

end SameFrame
end
end SafeSerialFour

#print axioms SafeSerialFour.SameFrame.pureN_extra_zero
