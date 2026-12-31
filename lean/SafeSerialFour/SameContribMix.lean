import SafeSerialFour.SafeCharFour
import SafeSerialFour.SameContribO

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
namespace PureSame

structure NAtJ (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : J) (kap a b : K) : Prop where
  A0 : A 0 f=0
  A1 : A 1 f=0
  A3 : A 3 f=a*A 2 f
  B0 : B f 0=0
  B2 : B f 2=kap*B f 1
  B3 : B f 3=0
  A2_ne : A 2 f≠0
  B1_ne : B f 1≠0

structure OAtJ (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : J) (a : K) : Prop where
  B0 : B f 0=0
  B1 : B f 1=0
  B3 : a*B f 3= -B f 2
  A3 : A 3 f=a*A 2 f
  A2_ne : A 2 f≠0
  B2_ne : B f 2≠0

variable {g h d f p : J}
variable (C : PureSame A B g h d) (T : SameTests A B)
include C T

theorem coexist_NN (N : NAtI A B f C.kap C.a C.b)
    (M : NAtJ A B p C.kap C.a C.b) : False := by
  have hf : A 1 f*B f 1≠0 := by simp [N.A1,C.kap_ne,N.A2_ne,N.B1_ne]
  have hp : A 2 p*B p 2≠0 := by simp [M.B2,C.kap_ne,M.A2_ne,M.B1_ne]
  have he:=T.activePair f p ⟨1,hf⟩ ⟨2,hp⟩
  have hk : C.a*C.b=C.kap := rfl
  have hZ : C.kap*C.kap*A 2 f*B f 1*A 2 p*B p 1=0 := by
    unfold pairTerm at he
    simp [Matrix.mul_apply,Fin.sum_univ_four,N.A0,N.A1,N.A3,N.B0,N.B2,N.B3,
      M.A0,M.A1,M.A3,M.B0,M.B2,M.B3] at he
    linear_combination -he-2*(C.kap*A 2 f*B f 1*A 2 p*B p 1)*hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero C.kap_ne C.kap_ne)
    N.A2_ne) N.B1_ne) M.A2_ne) M.B1_ne hZ

theorem coexist_OO [SafeCharFour K] (N : OAtI A B f C.b)
    (M : OAtJ A B p C.a) (htf : (B*A) f f=0) (htp : (B*A) p p=0) : False := by
  have hf : A 1 f*B f 1≠0 := mul_ne_zero N.A1_ne N.B1_ne
  have hp : A 2 p*B p 2≠0 := mul_ne_zero M.A2_ne M.B2_ne
  have hf3 : A 3 f≠0 := by
    intro hz
    have he:=N.A3
    rw [hz,mul_zero,zero_eq_neg] at he
    exact N.A1_ne he
  have hp3 : B p 3≠0 := by
    intro hz
    have he:=M.B3
    rw [hz,mul_zero,zero_eq_neg] at he
    exact M.B2_ne he
  have hpf : (B*A) p f≠0 := by
    have he : (B*A) p f=B p 3*A 3 f := by
      simp [Matrix.mul_apply,Fin.sum_univ_four,N.A0,N.A2,M.B0,M.B1]
    rw [he]
    exact mul_ne_zero hp3 hf3
  have hfp : (B*A) f p=0 := by
    have he:=T.activePair f p ⟨1,hf⟩ ⟨2,hp⟩
    simp [pairTerm,htf,htp,hpf] at he
    exact he
  have hgf : (B*A) g f=0 := by simp [C.gram_gf,N.A0,N.A2]
  have hhf : (B*A) h f=0 := by simp [C.gram_hf,N.A0,N.A2]
  have hpg : (B*A) p g=0 := by simp [C.gram_fg,M.B0,M.B1]
  have hph : (B*A) p h=0 := by simp [C.gram_fh,M.B0,M.B1]
  have hfh : (B*A) f g-(B*A) f h≠0 := by
    rw [C.gram_fg,C.gram_fh]
    have he : B f 0+C.x*B f 1-(B f 0+C.x'*B f 1)=(C.x-C.x')*B f 1 := by ring
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr C.xd) N.B1_ne
  have hgh : (B*A) g p-(B*A) h p≠0 := by
    rw [C.gram_gf,C.gram_hf]
    have he : A 0 p+C.y*A 2 p-(A 0 p+C.y'*A 2 p)=(C.y-C.y')*A 2 p := by ring
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr C.yd) M.A2_ne
  let L : Fin 4→J:=![f,p,g,h]
  have hd : ((B*A).submatrix L L).det≠0 := by
    have he : ((B*A).submatrix L L).det=
        (B*A) p f*((B*A) f g-(B*A) f h)*((B*A) g p-(B*A) h p) := by
      rw [det_four]
      simp [Matrix.submatrix_apply,L,C.gram_gg,C.gram_hh,C.gram_gh,C.gram_hg,
        htf,htp,hfp,hgf,hhf,hpg,hph]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hpf hfh) hgh
  have he : (B*A).submatrix L L=B.submatrix L id*A.submatrix id L := rfl
  rw [he,Matrix.det_mul] at hd
  have hfull : PairedFull A B f p g h :=
    ⟨(mul_ne_zero_iff.mp hd).2,(mul_ne_zero_iff.mp hd).1⟩
  have hr : (framePair A B f p).Reach 1 2 := by
    refine ⟨?_,Or.inl (Or.inl hf)⟩
    change (A 1 f*A 2 p-A 1 p*A 2 f)*
      (B f 1*B p 2-B f 2*B p 1)≠0
    simp [N.A2,M.B1,N.A1_ne,N.B1_ne,M.A2_ne,M.B2_ne]
  have ha : (A.submatrix ![1,2,0] ![f,p,g]).det≠0 := by
    have he : (A.submatrix ![1,2,0] ![f,p,g]).det=A 1 f*A 2 p := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.Ag,N.A0,N.A2]
    rw [he]
    exact mul_ne_zero N.A1_ne M.A2_ne
  have hb : (B.submatrix ![f,p,g] ![1,2,0]).det≠0 := by
    have he : (B.submatrix ![f,p,g] ![1,2,0]).det=B f 1*B p 2 := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,C.Bg,M.B0,M.B1]
    rw [he]
    exact mul_ne_zero N.B1_ne M.B2_ne
  exact T.forbids_chain (r:=1) (s:=2) (k:=0) (l:=3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hr ⟨ha,hb⟩ hfull

theorem no_mixed_cycle [SafeCharFour K] {t : J} {x y : K}
    (At : ∀ i,A i t=(![1,x,0,0] : Fin 4→K) i)
    (Bt : ∀ i,B t i=(![1,0,y,0] : Fin 4→K) i)
    (N : NAtI A B f C.kap C.a C.b) (M : OAtJ A B p C.a)
    (hpa : A 1 p≠0) (hTerm : tripleTerm (B*A) t p f≠0) : False := by
  obtain ⟨e,hf⟩:=T.fullOfTriple t p f hTerm
  have htc : A 0 t*B t 0≠0:=by simp [At,Bt]
  have hf1 : A 1 f*B f 1≠0:=by simp [N.A1,C.kap_ne,N.A2_ne,N.B1_ne]
  have hp2 : A 2 p*B p 2≠0:=mul_ne_zero M.A2_ne M.B2_ne
  have hp3A : A 3 p≠0:=by simp [M.A3,C.an,M.A2_ne]
  have hp3B : B p 3≠0:=by
    intro hz
    have he:=M.B3
    rw [hz,mul_zero,zero_eq_neg] at he
    exact M.B2_ne he
  have hp3 := mul_ne_zero hp3A hp3B
  rcases tripleTerm_has_paired_rows A B hTerm with h3|h3|h3|h3
  · apply T.allRetain 0 1 2 3 t p f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,htc⟩
    · exact ⟨2,hp2⟩
    · exact ⟨1,hf1⟩
  · apply T.allRetain 0 1 3 2 t p f e (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h3 hf
    intro z
    fin_cases z
    · exact ⟨0,htc⟩
    · exact ⟨2,hp3⟩
    · exact ⟨1,hf1⟩
  · have hNo:=T.noLocal (r:=0) (s:=2) (k:=3) (l:=1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h3 hf
    apply hNo 0 1 0 1
    refine ⟨?_,?_,Or.inl htc⟩
    · change A 0 t*A 2 p-A 0 p*A 2 t≠0
      simp [At,M.A2_ne]
    · change B t 0*B p 2-B t 2*B p 0≠0
      simp [Bt,M.B0,M.B2_ne]
  · let al:=A.submatrix (![1,2,3]:Fin 3→Fin 4) (![t,p,f]:Fin 3→J)
    let bl:=B.submatrix (![t,p,f]:Fin 3→J) (![1,2,3]:Fin 3→Fin 4)
    have hNo:=T.noLocal (r:=1) (s:=2) (k:=3) (l:=0) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h3 hf
    have h2 : al 1 1*bl 1 1≠0:=hp2
    have h3' : al 2 1*bl 1 2≠0:=hp3
    have he : al 0 1≠0∨bl 1 0≠0:=Or.inl hpa
    obtain ⟨i,j,u,hr⟩:=dense_local3_reach_two al bl h3.1 h3.2
      (i:=1) (j:=2) (k:=0) (g:=1) (by decide) (by decide) (by decide) h2 h3' he
    exact hNo i j 1 u hr

theorem coexist_NO [SafeCharFour K] (N : NAtI A B f C.kap C.a C.b)
    (M : OAtJ A B p C.a) (htp : (B*A) p p=0) : False := by
  have hf : A 1 f*B f 1≠0:=by simp [N.A1,C.kap_ne,N.A2_ne,N.B1_ne]
  have hp : A 2 p*B p 2≠0:=mul_ne_zero M.A2_ne M.B2_ne
  have hpf : (B*A) p f≠0 := by
    have he : (B*A) p f=B p 2*A 2 f := by
      simp [Matrix.mul_apply,Fin.sum_univ_four,N.A0,N.A3,M.B0,M.B1]
    rw [he]
    exact mul_ne_zero M.B2_ne N.A2_ne
  have hfp : (B*A) f p=0 := by
    have he:=T.activePair f p ⟨1,hf⟩ ⟨2,hp⟩
    simp [pairTerm,htp,hpf] at he
    exact he
  have hpa : A 1 p= -C.kap*A 2 p := by
    have he : B f 1*(A 1 p+C.kap*A 2 p)=0 := by
      have hkap : C.a*C.b=C.kap:=rfl
      simp [Matrix.mul_apply,Fin.sum_univ_four,N.B0,N.B2,N.B3,M.A3] at hfp
      linear_combination hfp-B f 1*A 2 p*hkap
    have hz:= (mul_eq_zero.mp he).resolve_left N.B1_ne
    linear_combination hz
  have hpa' : A 1 p≠0 := by rw [hpa]; exact mul_ne_zero (neg_ne_zero.mpr C.kap_ne) M.A2_ne
  have hpg : (B*A) p g=0:=by simp [C.gram_fg,M.B0,M.B1]
  have hph : (B*A) p h=0:=by simp [C.gram_fh,M.B0,M.B1]
  have hfg : (B*A) f g≠0:=by simp [C.gram_fg,N.B0,C.xn,N.B1_ne]
  have hfh : (B*A) f h≠0:=by simp [C.gram_fh,N.B0,C.x'n,N.B1_ne]
  have hEither : (B*A) g p≠0∨(B*A) h p≠0 := by
    by_contra hn
    push_neg at hn
    have h1:=hn.1
    have h2:=hn.2
    rw [C.gram_gf] at h1
    rw [C.gram_hf] at h2
    have he : (C.y-C.y')*A 2 p=0 := by linear_combination h1-h2
    exact mul_ne_zero (sub_ne_zero.mpr C.yd) M.A2_ne he
  rcases hEither with hgp|hhp
  · have ht : tripleTerm (B*A) g p f≠0 := by
      have he : tripleTerm (B*A) g p f=(B*A) g p*(B*A) p f*(B*A) f g := by
        simp [tripleTerm,C.gram_gg,htp,hfp,hpg] <;> ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero hgp hpf) hfg
    exact C.no_mixed_cycle T C.Ag C.Bg N M hpa' ht
  · have ht : tripleTerm (B*A) h p f≠0 := by
      have he : tripleTerm (B*A) h p f=(B*A) h p*(B*A) p f*(B*A) f h := by
        simp [tripleTerm,C.gram_hh,htp,hfp,hph] <;> ring
      rw [he]
      exact mul_ne_zero (mul_ne_zero hhp hpf) hfh
    exact C.no_mixed_cycle T C.Ah C.Bh N M hpa' ht

end PureSame
end
end SafeSerialFour

#print axioms SafeSerialFour.PureSame.coexist_NN
#print axioms SafeSerialFour.PureSame.coexist_OO
#print axioms SafeSerialFour.PureSame.coexist_NO
