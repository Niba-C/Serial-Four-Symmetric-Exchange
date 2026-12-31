import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleSameDifferential

open Matrix
open scoped BigOperators
namespace SafeSerialFour.FinalRanks.DoubleSame
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem partner_row_sum (hM : MinimumFailure A B) {t : K} {n d : J} {i j : Fin 4}
    (G : AtThree A B t n) (S : MixedShape A B d i j)
    (hi3 : i≠3) (hin : ¬IsActive A B d) : B d 0+B d 1=0 := by
  have hT:=mixedshape_zero_at_two hM G.center hi3 S
  have ha3 : A 3 d=0 := by
    rcases S.either with h|h
    · exact h 3 (by decide)
    · exact h.2.1
  have hnd : (B*A) n d≠0 := by rw [G.gram_out,ha3,sub_zero]; exact mul_ne_zero G.rn S.A2
  have hdn : (B*A) d n=0 := by
    simp [pairTerm,gram_trace_zero_of_inactive A B hin,hnd] at hT
    exact hT
  have he : (B*A) d n= -G.c*t*(B d 0+B d 1) := by
    simp [Matrix.mul_apply,Fin.sum_univ_four,G.col,vc3,S.B2] <;> ring
  rw [he] at hdn
  exact (mul_eq_zero.mp hdn).resolve_left (mul_ne_zero (neg_ne_zero.mpr G.cn) G.tn)

/-- The final actual witness. All four donors are original labels,
and both determinants of every nested prefix are nonzero. -/
theorem R_serial (hM : MinimumFailure A B) {t : K}
    {g h n f : J} {i j : Fin 4}
    (E : AtTwo A B t g i) (F : AtTwo A B t h j) (G : AtThree A B t n)
    (hij : i≠j) (hi3 : i≠3) (hj3 : j≠3)
    (R : RAtom A B t f i j) : False := by
  obtain ⟨d,hT⟩:=E.exists_partner hM
  have D:=partner_shape hM E F hij hi3 hj3 hT
  have hSum:=partner_row_sum hM G D hi3 (E.partner_inactive hM hT)
  have hi2 := E.ni
  have hj2 := F.ni
  have hD3 : A 3 d=0 := by
    rcases D.either with H|H
    · exact H 3 (by decide)
    · exact H.2.1
  have hDij : B d i+B d j=0 := by
    fin_cases i <;> fin_cases j <;> simp_all [add_comm] <;> linear_combination hSum
  have hiV : vc t i= -1 := by fin_cases i <;> simp_all [vc]
  have hjV : vc t j= -1 := by fin_cases j <;> simp_all [vc]
  have hiW : vc3 t i= -t := by fin_cases i <;> simp_all [vc3]
  have hjW : vc3 t j= -t := by fin_cases j <;> simp_all [vc3]
  have agi : A i g= -E.c := by simp [E.col,hiV]
  have agj : A j g= -E.c := by simp [E.col,hjV]
  have ag2 : A 2 g=0 := by simp [E.col,vc]
  have ag3 : A 3 g=E.c*(t-1) := by simp [E.col,vc]
  have bgi : B g i=E.r := by simp [E.row,diffRow]
  have bgj : B g j=0 := by simp [E.row,diffRow,Ne.symm hij,F.ni]
  have bg2 : B g 2= -E.r := by simp [E.row,diffRow,Ne.symm E.ni]
  have bg3 : B g 3=0 := by simp [E.row,diffRow,Ne.symm hi3]
  have ani : A i n= -(G.c*t) := by simp [G.col,hiW]
  have anj : A j n= -(G.c*t) := by simp [G.col,hjW]
  have an2 : A 2 n=G.c*(1-t) := by simp [G.col,vc3]
  have an3 : A 3 n=0 := by simp [G.col,vc3]
  have bni : B n i=0 := by simp [G.row,diffRow,E.ni,hi3]
  have bnj : B n j=0 := by simp [G.row,diffRow,F.ni,hj3]
  have bn2 : B n 2=G.r := by simp [G.row,diffRow]
  have bn3 : B n 3= -G.r := by simp [G.row,diffRow]
  have afj:=R.col_pure j (Ne.symm hij)
  have af2:=R.col_pure 2 (Ne.symm E.ni)
  have af3:=R.col_pure 3 (Ne.symm hi3)
  have hr : (framePair A B g f).Reach i j := by
    refine ⟨?_,Or.inl (Or.inl E.center.1)⟩
    change (A i g*A j f-A i f*A j g)*
      (B g i*B f j-B g j*B f i)≠0
    rw [agi,agj,afj,bgi,bgj,R.row_i,R.row_j]
    have hn : ((-E.c)*0-A i f*(-E.c))=E.c*A i f := by ring
    rw [hn,zero_mul,sub_zero]
    exact mul_ne_zero (mul_ne_zero E.cn R.col_ne)
      (mul_ne_zero E.rn (mul_ne_zero (sub_ne_zero.mpr G.tne) R.row_3))
  have htA : (A.submatrix ![i,j,2] ![g,f,n]).det≠0 := by
    have he : (A.submatrix ![i,j,2] ![g,f,n]).det=
        E.c*A i f*G.c*(1-t) := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,agi,agj,ag2,ani,anj,an2,afj,af2] <;> ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero E.cn R.col_ne) G.cn) (sub_ne_zero.mpr G.tne.symm)
  have htB : (B.submatrix ![g,f,n] ![i,j,2]).det≠0 := by
    have he : (B.submatrix ![g,f,n] ![i,j,2]).det=
        E.r*(t-1)*B f 3*G.r := by
      rw [Matrix.det_fin_three]
      simp [Matrix.submatrix_apply,bgi,bgj,bg2,bni,bnj,bn2,R.row_i,R.row_j,R.row_2,G.rn] <;> try ring_nf <;> simp [G.rn]
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero E.rn (sub_ne_zero.mpr G.tne)) R.row_3) G.rn
  have hfA : (A.submatrix ![i,j,2,3] ![g,f,n,d]).det≠0 := by
    have he : (A.submatrix ![i,j,2,3] ![g,f,n,d]).det=
        A i f*(t-1)*E.c*(t*G.c*A 2 d+A j d*(1-t)*G.c) := by
      rw [det_four]
      simp [Matrix.submatrix_apply,agi,agj,ag2,ag3,ani,anj,an2,an3,afj,af2,af3,D.Ai,hD3] <;> ring
    rw [he]
    have hh : t*G.c*A 2 d+A j d*(1-t)*G.c≠0 := by
      rcases D.either with H|H
      · rw [H j F.ni,zero_mul,zero_mul,add_zero]
        exact mul_ne_zero (mul_ne_zero G.tn G.cn) D.A2
      · rw [H.1]
        have eq : t*G.c*A 2 d+A 2 d*(1-t)*G.c=G.c*A 2 d := by ring
        rw [eq]
        exact mul_ne_zero G.cn D.A2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero R.col_ne (sub_ne_zero.mpr G.tne)) E.cn) hh
  have hfB : (B.submatrix ![g,f,n,d] ![i,j,2,3]).det≠0 := by
    have he : (B.submatrix ![g,f,n,d] ![i,j,2,3]).det=
        E.r*(t-1)*B f 3*G.r*(B d i+B d j+B d 3) := by
      rw [det_four]
      simp [Matrix.submatrix_apply,bgi,bgj,bg2,bg3,bni,bnj,bn2,bn3,
        R.row_i,R.row_j,R.row_2,D.B2] <;> ring
    rw [he,hDij,zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero E.rn (sub_ne_zero.mpr G.tne)) R.row_3) G.rn) D.B3
  have hf : PairedFull A B g f n d :=
    (pairedFull_iff_ordered A B hij E.ni hi3 F.ni hj3 (by decide) g f n d).mpr ⟨hfA,hfB⟩
  exact minimum_noFlag A B hM
    (serialFlag_of_reached_chain4 hij E.ni hi3 F.ni hj3 (by decide) hr ⟨htA,htB⟩ hf)

end
end SafeSerialFour.FinalRanks.DoubleSame

namespace SafeSerialFour.FinalRanks
open DoubleSame
noncomputable section
variable {K J : Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]

/-- The rank-(2,3) normalized partition 2+1+1, when the two
duplicate centers choose the same singleton class. -/
theorem no_double_same_target (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (P : NormalizedPlane A B)
    (t : K) (ht : t≠0) (ht1 : t≠1)
    (hz0 : P.z 0=0) (hz1 : P.z 1=0) (hz2 : P.z 2=1) (hz3 : P.z 3=t)
    {g h : J} (hg : Centered A B g 0) (hh : Centered A B h 1)
    (hAg : ∃c : K,c≠0∧∀k,A k g=c*(P.z k-P.z 2))
    (hAh : ∃c : K,c≠0∧∀k,A k h=c*(P.z k-P.z 2)) : False := by
  have hz (k : Fin 4) : P.z k=zc t k := by
    fin_cases k <;> simp [zc,hz0,hz1,hz2,hz3]
  obtain ⟨c,hc,ha⟩:=hAg
  obtain ⟨c',hc',ha'⟩:=hAh
  obtain ⟨E⟩:=atTwo_of_column P ht1 hz hg (by decide) hc ha
  obtain ⟨F⟩:=atTwo_of_column P ht1 hz hh (by decide) hc' ha'
  obtain ⟨n,⟨G⟩⟩:=choose_three P hMin ht ht1 hz E F
  obtain ⟨m,⟨D⟩⟩:=choose_dup P hMin ht ht1 hz E F
  obtain ⟨f,R|R⟩:=choose_R P hMin ht ht1 hz E F G D
  · exact R_serial hMin E F G (by decide) (by decide) (by decide) R
  · exact R_serial hMin F E G (by decide) (by decide) (by decide) R

end
end SafeSerialFour.FinalRanks

#print axioms SafeSerialFour.FinalRanks.DoubleSame.R_serial
#print axioms SafeSerialFour.FinalRanks.no_double_same_target
