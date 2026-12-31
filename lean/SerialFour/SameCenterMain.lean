import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.SameDual

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- Apply the literal normalized same-center argument after an actual
row permutation and independent nonzero test-factor scales. -/
theorem same_ordered_shape_zero (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hM : MinimumFailure A B) {c i j k : Fin 4} {g h d e : J}
    (hci : c≠i) (hcj : c≠j) (hck : c≠k) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hFull : PairedFull A B g h d e)
    (hgh : g≠h) (hgd : g≠d) (hhd : h≠d)
    (hg : A c g*B g c≠0) (hh : A c h*B h c≠0) (hd : A k d*B d k≠0)
    (hAi : A c g*A i h-A c h*A i g≠0)
    (hBj : B g c*B h j-B g j*B h c≠0)
    (hAjg : A j g=0) (hAjh : A j h=0)
    (hBgi : B g i=0) (hBhi : B h i=0)
    (hAcd : A c d=0) (hAid : A i d=0) (hAjd : A j d≠0)
    (hBdc : B d c=0) (hBdi : B d i≠0) (hBdj : B d j=0) :
    tripleTerm (B*A) g h d=0 := by
  classical
  obtain ⟨p,p0,p1,p2,p3⟩:=PairData.exists_perm_four c i j k hci hcj hck hij hik hjk
  let Ar:=chartA A p (fun _=>1)
  let Br:=chartB B p (fun _=>1)
  have hrM : MinimumFailure Ar Br := same_chart_min A B hM p
  have ha0g : Ar 0 g≠0 := by simpa [Ar,p0] using (mul_ne_zero_iff.mp hg).1
  have ha0h : Ar 0 h≠0 := by simpa [Ar,p0] using (mul_ne_zero_iff.mp hh).1
  have hb0g : Br g 0≠0 := by simpa [Br,p0] using (mul_ne_zero_iff.mp hg).2
  have hb0h : Br h 0≠0 := by simpa [Br,p0] using (mul_ne_zero_iff.mp hh).2
  have ha2d : Ar 2 d≠0 := by simpa [Ar,p2] using hAjd
  have hb1d : Br d 1≠0 := by simpa [Br,p1] using hBdi
  let wa : J→K := fun z=>if z=g then (Ar 0 g)⁻¹ else
    if z=h then (Ar 0 h)⁻¹ else if z=d then (Ar 2 d)⁻¹ else 1
  let wb : J→K := fun z=>if z=g then (Br g 0)⁻¹ else
    if z=h then (Br h 0)⁻¹ else if z=d then (Br d 1)⁻¹ else 1
  have wan : ∀ z,wa z≠0 := by
    intro z
    by_cases hzg : z=g <;> by_cases hzh : z=h <;> by_cases hzd : z=d <;>
      simp [wa,hzg,hzh,hzd,ha0g,ha0h,ha2d,hgh,hgh.symm,hgd,hgd.symm,hhd,hhd.symm]
  have wbn : ∀ z,wb z≠0 := by
    intro z
    by_cases hzg : z=g <;> by_cases hzh : z=h <;> by_cases hzd : z=d <;>
      simp [wb,hzg,hzh,hzd,hb0g,hb0h,hb1d,hgh,hgh.symm,hgd,hgd.symm,hhd,hhd.symm]
  let W : TestScale J K := ⟨wa,wb,wan,wbn⟩
  let a := testA W Ar
  let b := testB W Br
  have ag0 : a 0 g=1 := by simp [a,W,wa,ha0g]
  have ah0 : a 0 h=1 := by simp [a,W,wa,ha0h,hgh.symm]
  have bg0 : b g 0=1 := by simp [b,W,wb,hb0g]
  have bh0 : b h 0=1 := by simp [b,W,wb,hb0h,hgh.symm]
  have ad2 : a 2 d=1 := by simp [a,W,wa,ha2d,hgd.symm,hhd.symm]
  have bd1 : b d 1=1 := by simp [b,W,wb,hb1d,hgd.symm,hhd.symm]
  have ag2 : a 2 g=0 := (testA_zero W Ar 2 g).mpr (by simpa [Ar,p2] using hAjg)
  have ah2 : a 2 h=0 := (testA_zero W Ar 2 h).mpr (by simpa [Ar,p2] using hAjh)
  have bg1 : b g 1=0 := (testB_zero W Br g 1).mpr (by simpa [Br,p1] using hBgi)
  have bh1 : b h 1=0 := (testB_zero W Br h 1).mpr (by simpa [Br,p1] using hBhi)
  have ad0 : a 0 d=0 := (testA_zero W Ar 0 d).mpr (by simpa [Ar,p0] using hAcd)
  have ad1 : a 1 d=0 := (testA_zero W Ar 1 d).mpr (by simpa [Ar,p1] using hAid)
  have bd0 : b d 0=0 := (testB_zero W Br d 0).mpr (by simpa [Br,p0] using hBdc)
  have bd2 : b d 2=0 := (testB_zero W Br d 2).mpr (by simpa [Br,p2] using hBdj)
  have ad3 : a 3 d≠0 := (testA_ne W Ar 3 d).mpr
    (by simpa [Ar,p3] using (mul_ne_zero_iff.mp hd).1)
  have bd3 : b d 3≠0 := (testB_ne W Br d 3).mpr
    (by simpa [Br,p3] using (mul_ne_zero_iff.mp hd).2)
  have hAr : (Ar.submatrix (![0,1] : Fin 2→Fin 4) (![g,h] : Fin 2→J)).det≠0 := by
    rw [Matrix.det_fin_two]
    simpa [Matrix.submatrix_apply,Ar,p0,p1] using hAi
  have hBr : (Br.submatrix (![g,h] : Fin 2→J) (![0,2] : Fin 2→Fin 4)).det≠0 := by
    rw [Matrix.det_fin_two]
    simpa [Matrix.submatrix_apply,Br,p0,p2] using hBj
  have hAr' := (testA_det W Ar (![0,1] : Fin 2→Fin 4) (![g,h] : Fin 2→J)).mpr hAr
  have hBr' := (testB_det W Br (![0,2] : Fin 2→Fin 4) (![g,h] : Fin 2→J)).mpr hBr
  have hx : a 1 g≠a 1 h := by
    intro he
    apply hAr'
    change (a.submatrix ![0,1] ![g,h]).det=0
    rw [Matrix.det_fin_two]
    simp [Matrix.submatrix_apply,ag0,ah0,he]
  have hy : b g 2≠b h 2 := by
    intro he
    apply hBr'
    change (b.submatrix ![g,h] ![0,2]).det=0
    rw [Matrix.det_fin_two]
    simp [Matrix.submatrix_apply,bg0,bh0,he]
  let C : SameFrame a b g h d := by
    refine ⟨a 1 g,a 1 h,b g 2,b h 2,a 3 g,a 3 h,b g 3,b h 3,a 3 d,b d 3,
      hx,hy,ad3,bd3,?_,?_,?_,?_,?_,?_⟩
    all_goals intro z; fin_cases z <;>
      simp [ag0,ah0,bg0,bh0,ad2,bd1,ag2,ah2,bg1,bh1,ad0,ad1,bd0,bd2]
  let labs : Fin 4→J:=![g,h,d,e]
  have haR : Ar.submatrix id labs=(A.submatrix id labs).submatrix p id := by
    ext s t
    simp [Ar,Matrix.submatrix_apply]
  have hbR : Br.submatrix labs id=(B.submatrix labs id).submatrix id p := by
    ext s t
    simp [Br,Matrix.submatrix_apply]
  have hFullR : PairedFull Ar Br g h d e := by
    change (Ar.submatrix id labs).det≠0∧(Br.submatrix labs id).det≠0
    rw [haR,hbR,row_perm_det_ne_zero,col_perm_det_ne_zero]
    exact hFull
  have hFull' : PairedFull a b g h d e := (test_full W Ar Br).mpr hFullR
  have T : SameTests a b := scaled_sameTests Ar Br hrM W
  have Q : NoSecondPure a b := scaled_noSecondPure Ar Br hrM W
  obtain ⟨T',Q'⟩ := scaled_dualTests Ar Br hrM W
  have hz := C.triple_zero hFull' T Q T' Q'
  by_contra hn
  have hpGram : Br*Ar=B*A := chart_gram A B p (fun _=>1) (fun _=>one_ne_zero)
  have hn' : tripleTerm (Br*Ar) g h d≠0 := by rwa [hpGram]
  exact ((test_triple_ne W Ar Br g h d).mpr hn') hz

/-- Single omitted active donor, and the other two share their unique
retained center. The complete actual three-label Gram minor vanishes. -/
theorem minimum_same_center_retain_zero (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {r s k l : Fin 4} {g h d e : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h d) (hFull : PairedFull A B g h d e)
    (hg : A r g*B g r≠0) (hh : A r h*B h r≠0) (hd : A l d*B d l≠0)
    (hgo : A s g*B g s=0∧A k g*B g k=0)
    (hho : A s h*B h s=0∧A k h*B h k=0)
    (_hdo : A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0)
    (_htd : (B*A) d d≠0) :
    tripleTerm (B*A) g h d=0 := by
  obtain ⟨E⟩:=exists_orderedEndpointChart A B hrs hrk hrl hsk hsl hkl hTriple hFull
  have hgh : g≠h := fun eq=>E.f.injective.ne (by decide : (0:Fin 4)≠1) (E.f0.trans (eq.trans E.f1.symm))
  have hgd : g≠d := fun eq=>E.f.injective.ne (by decide : (0:Fin 4)≠2) (E.f0.trans (eq.trans E.f2.symm))
  have hhd : h≠d := fun eq=>E.f.injective.ne (by decide : (1:Fin 4)≠2) (E.f1.trans (eq.trans E.f2.symm))
  let al:=A.submatrix (![r,s,k] : Fin 3→Fin 4) (![g,h,d] : Fin 3→J)
  let bl:=B.submatrix (![g,h,d] : Fin 3→J) (![r,s,k] : Fin 3→Fin 4)
  have hNo := ordered_noLocalReach A B hMin hrs hrk hrl hsk hsl hkl hTriple hFull
  rcases local_same_center_shape al bl hTriple.1 hTriple.2 hNo
    (c:=0) (i:=1) (j:=2) (g:=0) (h:=1) (d:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hg hh hgo.1 hho.1 hgo.2 hho.2 with S|S
  · exact same_ordered_shape_zero A B hMin hrs hrk hrl hsk hsl hkl
      hFull hgh hgd hhd hg hh hd S.A_indep S.B_indep
      S.A_jg S.A_jh S.B_gi S.B_hi S.A_cd S.A_id S.A_jd S.B_dc S.B_di S.B_dj
  · exact same_ordered_shape_zero A B hMin hrk hrs hrl (Ne.symm hsk) hkl hsl
      hFull hgh hgd hhd hg hh hd S.A_indep S.B_indep
      S.A_jg S.A_jh S.B_gi S.B_hi S.A_cd S.A_id S.A_jd S.B_dc S.B_di S.B_dj

end
end SerialFour

#print axioms SerialFour.same_ordered_shape_zero
#print axioms SerialFour.minimum_same_center_retain_zero
