import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source33KindS
import SafeSerialFour.NoPure

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- An N2 opposite partner cannot point from a nonzero A coordinate of
a trace-zero active g to a nonzero B coordinate of g. -/
theorem N2_cross_obstruction [SafeCharFour K] (hMin : MinimumFailure A B)
    {g a : J} (hg : (B*A) g g=0) (hgAct : ∃ i,A i g*B g i≠0)
    (ha : (B*A) a a≠0) {r s : Fin 4} (hrs : r≠s)
    (hr : A r a*B a r≠0) (hs : A s a*B a s≠0)
    (hCross : ∀ i j : Fin 4,
      i≠j → i≠r → i≠s → j≠r → j≠s → A i a≠0 → B a i=0 →
      A j a=0 → B a j≠0 → A i g≠0 ∧ B g j≠0) : False := by
  obtain ⟨p,_,hp,_,_,_⟩ := minimum_nonzero_trace_multiply_active_shape A B hMin a ha hrs hr hs
  obtain ⟨i,j,hij,hir,his,hjr,hjs,hiA,hiB,hjA,hjB,hpA,hpB,hpAz,hpBz,_⟩ := hp.witness
  obtain ⟨hgi,hgj⟩ := hCross i j hij hir his hjr hjs hiA hiB hjA hjB
  have hgp : (B*A) g p≠0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · exact mul_ne_zero hgj hpA
    · intro k _ hk
      rw [hpAz k hk,mul_zero]
    · simp
  have hpg : (B*A) p g≠0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · exact mul_ne_zero hpB hgi
    · intro k _ hk
      rw [hpBz k hk,zero_mul]
    · simp
  have he := minimum_zero_trace_active_all_pair_zero A B hMin g hg hgAct p
  unfold pairTerm at he
  rw [hg,zero_mul,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero hgp hpg he

structure TypeSTraced (a : J) : Prop where
  trace_ne : (B*A) a a≠0
  a0 : A 0 a=0
  a1 : A 1 a≠0
  a2 : A 2 a=A 1 a
  a3 : A 3 a=0
  b0 : B a 0≠0
  b1 : B a 1=0
  b2 : B a 2= -B a 0
  b3 : B a 3=B a 0

theorem typeS_trace_masses [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a b : J, IsL A a ∧ (B*A) a a≠0 ∧ IsNeutral A B b ∧ (B*A) b b≠0 := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hL (d : J) (hd : IsL A d) : (B*A) d d=y A d*Y B d := by
    have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
    obtain ⟨hz,hw⟩ := hProp d hd
    rw [adapted_gram A B,hx,hz,hw]
    ring
  have hs : ∑ d : J,y A d*Y B d = 1 := by
    simpa [Y,Matrix.one_apply] using sum_y_col A B hMin.1 0
  obtain ⟨a,ha⟩ : ∃ a : J,y A a*Y B a≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a≠0 := by rwa [hL a haL]
  have ht := gram_trace A B hMin.1
  have hd : ∑ d : J,((B*A) d d-y A d*Y B d)=(3:K) := by
    rw [Finset.sum_sub_distrib]
    change (B*A).trace - (∑ d : J,y A d*Y B d) = 3
    rw [ht,hs]
    ring
  obtain ⟨b,hb⟩ : ∃ b : J,(B*A) b b-y A b*Y B b≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at hd
    exact (SafeCharFour.three_ne (K:=K)) hd.symm
  have hby : y A b=0 := by
    by_contra hn
    exact hb (by rw [hL b hn,sub_self])
  have hbX : X B b=0 := by
    by_contra hn
    exact hb (by rw [R_trace_zero A B h hSource hn,hby,zero_mul,sub_zero])
  exact ⟨a,b,haL,haN,⟨hby,hbX⟩,by simpa [hby] using hb⟩

theorem exists_typeS_traced [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hProp : ∀ d,IsL A d → Z B d=0 ∧ W B d*u A d=0) :
    ∃ a : J, TypeSTraced A B a := by
  obtain ⟨a,b,haL,haN,hbNeu,hbN⟩ := typeS_trace_masses A B hMin h hSource hProp
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have haX := (L_R_disjoint A B h hgPair a).resolve_left haL
  obtain ⟨haZ,hWU⟩ := hProp a haL
  have haB3 : B a 3=B a 0 := sub_eq_zero.mp haZ
  have hW : W B a≠0 := by
    have hc := (cross_nonzero_of_traced_pair haN hbN (minimum_trace_pair_zero A B hMin a b haN hbN)).1
    rw [adapted_gram A B,haX,hbNeu.1,haZ] at hc
    simp only [zero_mul,mul_zero,zero_add,add_zero] at hc
    exact (mul_ne_zero_iff.mp hc).1
  have hu := (mul_eq_zero.mp hWU).resolve_left hW
  have haB2 : B a 2≠0 := hW
  have haA2 : A 2 a=A 1 a := sub_eq_zero.mp hu
  have haB0 : B a 0≠0 := by
    rw [adapted_gram A B,haX,haZ,hWU] at haN
    simpa [Y] using (mul_ne_zero_iff.mp (by simpa [and_comm] using haN : y A a*Y B a≠0)).2
  have haB1 : B a 1=0 := by
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin a haN).2
    fin_cases i <;> simp_all
  have haB2eq : B a 2= -B a 0 := by unfold X at haX; rw [haB1,add_zero] at haX; linear_combination haX
  have haA1 : A 1 a≠0 := by
    by_contra hn
    have haA2z := haA2.trans hn
    by_cases h0 : A 0 a=0
    · have ha3 : A 3 a≠0 := by intro he; apply haN; simp [Matrix.mul_apply,Fin.sum_univ_four,h0,hn,haA2z,he]
      obtain ⟨i,hi,hNZ⟩ := (minimum_no_pure_active A B hMin ha3 (by rwa [haB3])).1
      fin_cases i <;> simp_all
    · by_cases h3 : A 3 a=0
      · obtain ⟨i,hi,hNZ⟩ := (minimum_no_pure_active A B hMin h0 haB0).1
        fin_cases i <;> simp_all
      · apply N2_cross_obstruction A B hMin (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
          haN (r:=0) (s:=3) (by decide) (mul_ne_zero h0 haB0) (mul_ne_zero h3 (by rwa [haB3]))
        intro i j hij hi0 hi3 hj0 hj3 hiA hiB hjA hjB
        fin_cases i <;> simp_all
  have haA2n : A 2 a≠0 := by rwa [haA2]
  have haA0 : A 0 a=0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := (minimum_nonzero_trace_no_dense A B hMin a haN).1
    have haA3 : A 3 a=0 := by fin_cases i <;> simp_all
    apply N2_cross_obstruction A B hMin (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
      haN (r:=0) (s:=2) (by decide) (mul_ne_zero hn haB0) (mul_ne_zero haA2n haB2)
    intro i j hij hi0 hi2 hj0 hj2 hiA hiB hjA hjB
    fin_cases i <;> fin_cases j <;> simp_all [h.a0,h.a1,h.a2,h.a3,h.b0,h.b1,h.b2,h.b3,h.gamma_ne]
  have haA3 : A 3 a=0 := by
    by_contra hn
    apply N2_cross_obstruction A B hMin (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
      haN (r:=2) (s:=3) (by decide) (mul_ne_zero haA2n haB2) (mul_ne_zero hn (by rwa [haB3]))
    intro i j hij hi2 hi3 hj2 hj3 hiA hiB hjA hjB
    fin_cases i <;> fin_cases j <;> simp_all [h.a0,h.a1,h.a2,h.a3,h.b0,h.b1,h.b2,h.b3,h.gamma_ne]
  exact ⟨a,⟨haN,haA0,haA1,haA2,haA3,haB0,haB1,haB2eq,haB3⟩⟩

#print axioms N2_cross_obstruction
#print axioms typeS_trace_masses
#print axioms exists_typeS_traced

end SafeSerialFour.Source33
