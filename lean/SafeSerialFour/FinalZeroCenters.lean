import SafeSerialFour.SafeCharFour
import SafeSerialFour.FinalZeroNormalize
import SafeSerialFour.FinalPartner

open Matrix
namespace SafeSerialFour.FinalRanks
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure ZC0 (d : J) : Prop where
  center : Centered A B d 0
  a0 : A 0 d≠0
  a1 : A 1 d=0
  a2 : A 2 d=0
  a3 : A 3 d=A 0 d
  b0 : B d 0≠0
  b1 : B d 1≠0
  b2 : B d 2= -B d 1
  b3 : B d 3=0

structure ZC1 (d : J) : Prop where
  center : Centered A B d 1
  a0 : A 0 d=A 1 d
  a1 : A 1 d≠0
  a2 : A 2 d=A 1 d
  a3 : A 3 d=0
  b0 : B d 0=0
  b1 : B d 1≠0
  b2 : B d 2=0
  b3 : B d 3=B d 1

structure ZC2 (d : J) : Prop where
  center : Centered A B d 2
  a0 : A 0 d=A 2 d
  a1 : A 1 d=A 2 d
  a2 : A 2 d≠0
  a3 : A 3 d=0
  b0 : B d 0=0
  b1 : B d 1=0
  b2 : B d 2≠0
  b3 : B d 3=B d 2

structure ZC3 (d : J) : Prop where
  center : Centered A B d 3
  a0 : A 0 d=A 3 d
  a1 : A 1 d=0
  a2 : A 2 d=0
  a3 : A 3 d≠0
  b0 : B d 0=0
  b3 : B d 3≠0
  bsum : B d 1+B d 2=B d 3

theorem centered_B_zero {d : J} {i k : Fin 4} (h : Centered A B d i)
    (hki : k≠i) (ha : A k d≠0) : B d k=0 := by
  by_contra hn
  exact hki (h.2 k (mul_ne_zero ha hn))

theorem zero_center0 [SafeCharFour K] (hMin : MinimumFailure A B) (Z : ZeroModel A B)
    {d : J} (hd : Centered A B d 0) : ZC0 A B d := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd.1
  obtain ⟨a,ha',hs⟩ := Z.col_shape d (hd.active A B)
  have hRel := Z.row_relation d (hd.active A B)
  rcases hs with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
  · have hb1 := centered_B_zero A B hd (show (1:Fin 4)≠0 by decide) (by rwa [h1])
    have hb2 := centered_B_zero A B hd (show (2:Fin 4)≠0 by decide) (by rwa [h2])
    have hb3 : B d 3=0 := by simpa [hb1,hb2] using hRel.symm
    obtain ⟨i,hi,hNZ⟩ := (minimum_no_pure_active A B hMin ha hb).2
    fin_cases i <;> simp_all
  · have hb3 := centered_B_zero A B hd (show (3:Fin 4)≠0 by decide) (by rwa [h3])
    have hb2 : B d 2= -B d 1 := by rw [hb3] at hRel; linear_combination hRel
    have hb1 : B d 1≠0 := by
      by_contra hn
      obtain ⟨i,hi,hNZ⟩ := (minimum_no_pure_active A B hMin ha hb).2
      fin_cases i <;> simp_all
    exact ⟨hd,ha,h1,h2,h3.trans h0.symm,hb,hb1,hb2,hb3⟩

theorem zero_center1 (Z : ZeroModel A B) {d : J} (hd : Centered A B d 1) : ZC1 A B d := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd.1
  obtain ⟨a,ha',hs⟩ := Z.col_shape d (hd.active A B)
  rcases hs with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
  · have hb0 := centered_B_zero A B hd (show (0:Fin 4)≠1 by decide) (by rwa [h0])
    have hb2 := centered_B_zero A B hd (show (2:Fin 4)≠1 by decide) (by rwa [h2])
    have hb3 := Z.row_relation d (hd.active A B)
    rw [hb2,add_zero] at hb3
    exact ⟨hd,h0.trans h1.symm,ha,h2.trans h1.symm,h3,hb0,hb,hb2,hb3.symm⟩
  · exact False.elim (ha h1)

theorem zero_center2 (Z : ZeroModel A B) {d : J} (hd : Centered A B d 2) : ZC2 A B d := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd.1
  obtain ⟨a,ha',hs⟩ := Z.col_shape d (hd.active A B)
  rcases hs with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
  · have hb0 := centered_B_zero A B hd (show (0:Fin 4)≠2 by decide) (by rwa [h0])
    have hb1 := centered_B_zero A B hd (show (1:Fin 4)≠2 by decide) (by rwa [h1])
    have hb3 := Z.row_relation d (hd.active A B)
    rw [hb1,zero_add] at hb3
    exact ⟨hd,h0.trans h2.symm,h1.trans h2.symm,ha,h3,hb0,hb1,hb,hb3.symm⟩
  · exact False.elim (ha h2)

theorem zero_center3 (Z : ZeroModel A B) {d : J} (hd : Centered A B d 3) : ZC3 A B d := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hd.1
  obtain ⟨a,ha',hs⟩ := Z.col_shape d (hd.active A B)
  rcases hs with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
  · exact False.elim (ha h3)
  · have hb0 := centered_B_zero A B hd (show (0:Fin 4)≠3 by decide) (by rwa [h0])
    exact ⟨hd,h0.trans h3.symm,h1,h2,ha,hb0,hb,Z.row_relation d (hd.active A B)⟩

/-- Mixed T vanishes when the partner has B nonzero at the center
of a two-coordinate column (the senior column-partner shape would
require a three-coordinate column). -/
theorem two_A_forces_T_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} {i j : Fin 4} (hg : Centered A B g i)
    (hA : ∀ k,A k g≠0→k=i∨k=j)
    (hd : B d i≠0) : pairTerm (B*A) g d=0 := by
  by_contra hn
  obtain ⟨l,hp⟩ := center_column_partner A B hMin hg.1 hn hd
  obtain ⟨u,v,hiu,hiv,hlu,hlv,huv⟩ := PairData.exists_complement_pair i l hp.ne
  have h1 := hA u (hp.gRest u hiu.symm hlu.symm).1
  have h2 := hA v (hp.gRest v hiv.symm hlv.symm).1
  exact huv ((h1.resolve_left hiu.symm).trans (h2.resolve_left hiv.symm).symm)

theorem two_B_forces_T_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} {i j : Fin 4} (hg : Centered A B g i)
    (hB : ∀ k,B g k≠0→k=i∨k=j)
    (hd : A i d≠0) : pairTerm (B*A) g d=0 := by
  by_contra hn
  obtain ⟨l,hp⟩ := center_row_partner A B hMin hg.1 hn hd
  obtain ⟨u,v,hiu,hiv,hlu,hlv,huv⟩ := PairData.exists_complement_pair i l hp.ne
  have h1 := hB u (hp.gRest u hiu.symm hlu.symm).1
  have h2 := hB v (hp.gRest v hiv.symm hlv.symm).1
  exact huv ((h1.resolve_left hiu.symm).trans (h2.resolve_left hiv.symm).symm)

theorem ZC0.Tzero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} (hg : ZC0 A B g) (hd : B d 0≠0) : pairTerm (B*A) g d=0 :=
  two_A_forces_T_zero A B hMin hg.center (j:=3)
    (by intro k hk; fin_cases k <;> simp_all [hg.a1,hg.a2]) hd

theorem ZC3.Tzero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} (hg : ZC3 A B g) (hd : B d 3≠0) : pairTerm (B*A) g d=0 :=
  two_A_forces_T_zero A B hMin hg.center (j:=0)
    (by intro k hk; fin_cases k <;> simp_all [hg.a1,hg.a2]) hd

theorem ZC1.Tzero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} (hg : ZC1 A B g) (hd : A 1 d≠0) : pairTerm (B*A) g d=0 :=
  two_B_forces_T_zero A B hMin hg.center (j:=3)
    (by intro k hk; fin_cases k <;> simp_all [hg.b0,hg.b2]) hd

theorem ZC2.Tzero [SafeCharFour K] (hMin : MinimumFailure A B)
    {g d : J} (hg : ZC2 A B g) (hd : A 2 d≠0) : pairTerm (B*A) g d=0 :=
  two_B_forces_T_zero A B hMin hg.center (j:=3)
    (by intro k hk; fin_cases k <;> simp_all [hg.b0,hg.b1]) hd

#print axioms zero_center0
#print axioms two_A_forces_T_zero
#print axioms two_B_forces_T_zero
end SafeSerialFour.FinalRanks
