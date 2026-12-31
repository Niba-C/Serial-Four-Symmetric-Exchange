import SafeSerialFour.SafeCharFour
import SafeSerialFour.DoubleCycleResidual
open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}

theorem PureAtom.inactive {d : J} {a b : Fin 4} (D : PureAtom A B d a b) (hab : a≠b) :
    ¬IsActive A B d := by
  rintro ⟨i,ha,hb⟩
  by_cases hi : i=a
  · exact hb (D.B_zero i (hi.symm ▸ hab))
  · exact ha (D.A_zero i hi)

namespace CycleBlockData
variable {r s k l : Fin 4} {g h p q : J}
variable (C : CycleBlockData A B r s k l g h p q)
include C

theorem sum_F [SafeCharFour K] (hMin : MinimumFailure A B) : ∑ d:J,C.F d=0 := by
  have h1 : (∑ d:J,(A k d-A s d)*B d l)=0 := by
    calc
      _ = (A*B) k l-(A*B) s l := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hMin.1,Matrix.one_apply_ne C.hkl,Matrix.one_apply_ne C.hsl,sub_self]
  have h2 : (∑ d:J,(A l d-A r d)*B d k)=0 := by
    calc
      _ = (A*B) l k-(A*B) r k := by
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hMin.1,Matrix.one_apply_ne (Ne.symm C.hkl),Matrix.one_apply_ne C.hrk,sub_self]
  simp [F,Finset.sum_add_distrib,h1,h2]

theorem impossible [SafeCharFour K] (hMin : MinimumFailure A B) (hTrace : AllActiveTraced A B)
    (hAll : ∀d,IsActive A B d→d=g∨d=h∨d=p∨d=q)
    (hCoeffG : A r g*B g r=1) (hCoeffH : A s h*B h s=1)
    (hCoeffP : A k p*B p k=1) (hCoeffQ : A l q*B q l=1) : False := by
  classical
  obtain ⟨d1,D1,hD1,hU1⟩ := C.G.mandatory_partner C.H C.P hMin hTrace
    C.hrs C.hrk C.hrl C.hsk C.hsl C.hkl C.Bg C.Bh C.Bp
  obtain ⟨d2,D2,hD2,hU2⟩ := C.H.mandatory_partner C.G C.Q hMin hTrace
    (Ne.symm C.hrs) C.hsl C.hsk C.hrl C.hrk (Ne.symm C.hkl) C.Bh C.Bg C.Bq
  obtain ⟨d3,D3,hD3,hU3⟩ := C.P.mandatory_partner C.Q C.H hMin hTrace
    C.hkl (Ne.symm C.hsk) (Ne.symm C.hrk) (Ne.symm C.hsl) (Ne.symm C.hrl)
    (Ne.symm C.hrs) C.Bp C.Bq C.Bh
  obtain ⟨d4,D4,hD4,hU4⟩ := C.Q.mandatory_partner C.P C.G hMin hTrace
    (Ne.symm C.hkl) (Ne.symm C.hrl) (Ne.symm C.hsl) (Ne.symm C.hrk) (Ne.symm C.hsk)
    C.hrs C.Bq C.Bp C.Bg
  have hActG := C.G.active
  have hActH := C.H.active
  have hActP := C.P.active
  have hActQ := C.Q.active
  have hIn3 := D3.inactive C.hsl
  have hIn4 := D4.inactive C.hrk
  have hne34 : d3≠d4 := fun he=>D3.A_ne (he.symm ▸ D4.A_zero s (Ne.symm C.hrs))
  have Gk : B g k= -B g r := by linear_combination C.G.Bsum-C.Bg
  have Hl : B h l= -B h s := by linear_combination C.H.Bsum-C.Bh
  have Ps : B p s= -B p k := by linear_combination C.P.Bsum-C.Bp
  have Qr : B q r= -B q l := by linear_combination C.Q.Bsum-C.Bq
  have FG : C.F g=1 := by
    unfold F
    rw [C.G.Aj,C.G.Ajp,C.G.Aip,C.Bg,Gk]
    linear_combination hCoeffG
  have FH : C.F h=1 := by
    unfold F
    rw [C.H.Ajp,C.H.Aj,C.H.Aip,C.Bh,Hl]
    linear_combination hCoeffH
  have FP : C.F p=1 := by
    unfold F
    rw [C.P.Aj,C.P.Ajp,C.P.Aip,C.P.Bip]
    linear_combination hCoeffP
  have FQ : C.F q=1 := by
    unfold F
    rw [C.Q.Aj,C.Q.Ajp,C.Q.Aip,C.Q.Bip]
    linear_combination hCoeffQ
  have FD1 : C.F d1=0 := by
    unfold F
    rw [D1.B_zero l (Ne.symm C.hsl),D1.B_zero k (Ne.symm C.hsk)]
    ring
  have FD2 : C.F d2=0 := by
    unfold F
    rw [D2.B_zero l (Ne.symm C.hrl),D2.B_zero k (Ne.symm C.hrk)]
    ring
  have FD3 : C.F d3= -3 := by
    unfold F
    rw [D3.A_zero k (Ne.symm C.hsk),D3.A_zero l (Ne.symm C.hsl),D3.A_zero r C.hrs,
      D3.B_zero k C.hkl]
    linear_combination -hD3
  have FD4 : C.F d4= -3 := by
    unfold F
    rw [D4.A_zero k (Ne.symm C.hrk),D4.A_zero l (Ne.symm C.hrl),D4.A_zero s (Ne.symm C.hrs),
      D4.B_zero l (Ne.symm C.hkl)]
    linear_combination -hD4
  have hPoint (e : J) : C.F e=(if IsActive A B e then (1:K) else 0)-
      (if e=d3 then 3 else 0)-(if e=d4 then 3 else 0) := by
    by_cases hAct : IsActive A B e
    · have he3 : e≠d3 := fun he=>hIn3 (he ▸ hAct)
      have he4 : e≠d4 := fun he=>hIn4 (he ▸ hAct)
      rw [if_pos hAct,if_neg he3,if_neg he4,sub_zero,sub_zero]
      rcases hAll e hAct with he|he|he|he
      · exact he.symm ▸ FG
      · exact he.symm ▸ FH
      · exact he.symm ▸ FP
      · exact he.symm ▸ FQ
    · rw [if_neg hAct]
      by_cases he3 : e=d3
      · subst e; rw [if_pos rfl,if_neg hne34,sub_zero,zero_sub]; exact FD3
      · rw [if_neg he3,sub_zero]
        by_cases he4 : e=d4
        · subst e; rw [if_pos rfl,zero_sub]; exact FD4
        · rw [if_neg he4,sub_zero]
          by_cases he1 : e=d1
          · exact he1.symm ▸ FD1
          · by_cases he2 : e=d2
            · exact he2.symm ▸ FD2
            · by_contra hn
              exact C.residual_serial hMin
                (C.residual_shape hAct (hU1 e he1) (hU2 e he2) (hU3 e he3) (hU4 e he4) hn) D1
  have hgh : g≠h := fun he=>C.G.Bi (he.symm ▸ C.H.Bip)
  have hgp : g≠p := fun he=>C.G.Ai (he.symm ▸ C.P.Ajp)
  have hgq : g≠q := fun he=>C.G.Ai (he.symm ▸ C.Q.Aj)
  have hhp : h≠p := fun he=>C.H.Ai (he.symm ▸ C.P.Aj)
  have hhq : h≠q := fun he=>C.H.Ai (he.symm ▸ C.Q.Ajp)
  have hpq : p≠q := fun he=>C.P.Bi (he.symm ▸ C.Q.Bip)
  have hS : Finset.univ.filter (fun e=>IsActive A B e)={g,h,p,q} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨hAll e,fun he=>by rcases he with he|he|he|he <;> subst e <;> assumption⟩
  have hCard : (Finset.univ.filter (fun e=>IsActive A B e)).card=4 := by
    rw [hS]; simp [hgh,hgp,hgq,hhp,hhq,hpq]
  have hSum := C.sum_F hMin
  rw [Finset.sum_congr rfl (fun d _=>hPoint d),Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hSum
  have h4 : (∑e:J,if IsActive A B e then (1:K) else 0)=4 := by
    rw [←Finset.sum_filter,Finset.sum_const,hCard]
    norm_num
  have h3 (d : J) : (∑e:J,if e=d then (3:K) else 0)=3 := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he; simp [he]
    · simp
  rw [h4,h3 d3,h3 d4] at hSum
  exact SafeCharFour.two_ne (by linear_combination -hSum)

end CycleBlockData
end
end SafeSerialFour

#print axioms SafeSerialFour.CycleBlockData.impossible
