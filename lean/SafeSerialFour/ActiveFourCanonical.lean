import SafeSerialFour.ActiveFourShape

open Matrix
namespace SafeSerialFour.ActiveFourShape
noncomputable section
variable {K : Type} [Field K]

theorem no_two_any (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    {a b:Fin 4} (hz:C a a=0∨C b b=0) (hab:C a b≠0) : C b a=0 := by
  rcases hz with h|h
  · exact no_two C hp h hab
  · by_contra hba
    exact hab (no_two C hp h hba)

def cycleMatrix (t p q r s:K) : Mat4 K :=
  !![t,p,0,0; 0,0,q,0; 0,0,0,r; s,0,0,0]
def twoMatrix (t a b u c e d:K) : Mat4 K :=
  !![t,a,c,0; b,u,0,0; 0,0,0,e; 0,d,0,0]

theorem cycle_shape (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    (ht:∀ i j k,tripleTerm C i j k=0)
    (h1:C 1 1=0) (h2:C 2 2=0) (h3:C 3 3=0)
    (h01:C 0 1≠0) (h12:C 1 2≠0) (h23:C 2 3≠0) (h30:C 3 0≠0) :
    C=cycleMatrix (C 0 0) (C 0 1) (C 1 2) (C 2 3) (C 3 0) := by
  have z10:=no_two_any C hp (Or.inr h1) h01
  have z21:=no_two_any C hp (Or.inl h1) h12
  have z32:=no_two_any C hp (Or.inl h2) h23
  have z03:=no_two_any C hp (Or.inl h3) h30
  have z02:C 0 2=0 := by
    by_contra h
    exact no_three C hp ht h2 h23 h30 h
  have z20:C 2 0=0 := by
    by_contra h
    exact no_three C hp ht h2 h h01 h12
  have z13:C 1 3=0 := by
    by_contra h
    exact no_three C hp ht h1 h h30 h01
  have z31:C 3 1=0 := by
    by_contra h
    exact no_three C hp ht h3 h h12 h23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix,h1,h2,h3,z10,z21,z32,z03,z02,z20,z13,z31]

theorem two_shape (C:Mat4 K) (hp:∀ i j,pairTerm C i j=0)
    (ht:∀ i j k,tripleTerm C i j k=0)
    (h0:C 0 0≠0) (h1:C 1 1≠0) (h2:C 2 2=0) (h3:C 3 3=0)
    (h02:C 0 2≠0) (h23:C 2 3≠0) (h31:C 3 1≠0) (h10:C 1 0≠0) :
    C=twoMatrix (C 0 0) (C 0 1) (C 1 0) (C 1 1) (C 0 2) (C 2 3) (C 3 1) := by
  have z20:=no_two_any C hp (Or.inr h2) h02
  have z32:=no_two_any C hp (Or.inl h2) h23
  have z13:=no_two_any C hp (Or.inl h3) h31
  have z03:C 0 3=0 := by
    by_contra h
    exact no_three C hp ht h3 h31 h10 h
  have z30:C 3 0=0 := by
    by_contra h
    exact no_three C hp ht h3 h h02 h23
  have z12:C 1 2=0 := by
    by_contra h
    exact no_three C hp ht h2 h23 h31 h
  have z21:C 2 1=0 := by
    by_contra h
    exact no_three C hp ht h2 h h10 h02
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoMatrix,h2,h3,z20,z32,z13,z03,z30,z12,z21]

/-- Finite four-cycle flag reorder. True flags are the traced labels.
No isolated zero flag between two true flags, and at least one zero. -/
def FlagOrder (z:Fin 4 → Bool) : Prop :=
  ∃ a b c d:Fin 4,a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d∧
    ((b=a+1∧c=b+1∧d=c+1∧a=d+1∧z b=false∧z c=false∧z d=false)∨
    (c=a+1∧d=c+1∧b=d+1∧a=b+1∧z a=true∧z b=true∧z c=false∧z d=false))

theorem flag_order_literal :
    ∀ a b c d:Bool,
    (∃ i:Fin 4, (![a,b,c,d] : Fin 4 → Bool) i=false) →
    (∀ i:Fin 4, (![a,b,c,d] : Fin 4 → Bool) i=true →
      (![a,b,c,d] : Fin 4 → Bool) (i+1)=false →
      (![a,b,c,d] : Fin 4 → Bool) (i+2)=true → False) →
    FlagOrder ![a,b,c,d] := by
  unfold FlagOrder
  decide

theorem flag_order (z:Fin 4 → Bool) (hn:∃ i,z i=false)
    (hnb:∀ i,z i=true → z (i+1)=false → z (i+2)=true → False) :
    FlagOrder z := by
  have he:z=![z 0,z 1,z 2,z 3] := by funext i; fin_cases i <;> rfl
  rw [he] at hn hnb ⊢
  exact flag_order_literal _ _ _ _ hn hnb

/-- Up to simultaneous donor reordering an actual nonsingular principal
four matrix with the pair/triple restrictions has exactly the weighted
cycle or the weighted rank-one two-trace cycle shape. No normalization
of field elements is needed. -/
theorem canonical (C:Mat4 K) (hdet:C.det≠0)
    (hp:∀ i j,pairTerm C i j=0) (ht:∀ i j k,tripleTerm C i j k=0) :
    ∃ f:Equiv.Perm (Fin 4),
      (∃ t p q r s:K,p≠0∧q≠0∧r≠0∧s≠0∧C.submatrix f f=cycleMatrix t p q r s)∨
      (∃ t a b u c e d:K,t≠0∧a≠0∧b≠0∧u≠0∧c≠0∧e≠0∧d≠0∧
        a*b=t*u∧C.submatrix f f=twoMatrix t a b u c e d) := by
  classical
  obtain ⟨g,h01,h12,h23,h30⟩ := cycle_exists C hdet hp ht
  let z (i:Fin 4):Bool := decide (C (g i) (g i)≠0)
  have hz : ∃ i,z i=false := by
    by_contra! hh
    have H : ∀ i,C i i≠0 := by
      intro i
      have H' := hh (g.symm i)
      have he:z (g.symm i)=true := Bool.eq_true_of_ne_false H'
      simpa [z] using he
    exact hdet (all_traced_singular C H hp ht)
  have hCycle (i:Fin 4):C (g i) (g (i+1))≠0 := by
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h30
  have hn (i:Fin 4) : z i=true↔C (g i) (g i)≠0 := by simp [z]
  have hz' (i:Fin 4) : z i=false↔C (g i) (g i)=0 := by simp [z]
  have hnb (i:Fin 4) (hi:z i=true) (hj:z (i+1)=false) (hk:z (i+2)=true) : False := by
    have he : i+1+1=i+2 := by rw [add_assoc] <;> rfl
    exact no_between C hp ht ((hn i).mp hi) ((hz' (i+1)).mp hj) ((hn (i+2)).mp hk)
      (hCycle i) (he ▸ hCycle (i+1))
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,h⟩ := flag_order z hz hnb
  obtain ⟨e,e0,e1,e2,e3⟩ := PairData.exists_perm_four a b c d hab hac had hbc hbd hcd
  let f := e.trans g
  let D := C.submatrix f f
  have hDpair (i j:Fin 4) : pairTerm D i j=0 := by simpa [D,pairTerm] using hp (f i) (f j)
  have hDtr (i j k:Fin 4) : tripleTerm D i j k=0 := by simpa [D,tripleTerm] using ht (f i) (f j) (f k)
  have eval0 : f 0=g a := by simp [f,e0]
  have eval1 : f 1=g b := by simp [f,e1]
  have eval2 : f 2=g c := by simp [f,e2]
  have eval3 : f 3=g d := by simp [f,e3]
  refine ⟨f,?_⟩
  rcases h with ⟨eab,ebc,ecd,eda,hb,hc,hd⟩|⟨eac,ecd,edb,eba,ha,hb,hc,hd⟩
  · have z1:D 1 1=0 := by simpa [D,eval1] using (hz' b).mp hb
    have z2:D 2 2=0 := by simpa [D,eval2] using (hz' c).mp hc
    have z3:D 3 3=0 := by simpa [D,eval3] using (hz' d).mp hd
    have p:D 0 1≠0 := by simpa [D,eval0,eval1,eab] using hCycle a
    have q:D 1 2≠0 := by simpa [D,eval1,eval2,ebc] using hCycle b
    have r:D 2 3≠0 := by simpa [D,eval2,eval3,ecd] using hCycle c
    have s:D 3 0≠0 := by simpa [D,eval3,eval0,eda] using hCycle d
    exact Or.inl ⟨D 0 0,D 0 1,D 1 2,D 2 3,D 3 0,p,q,r,s,
      cycle_shape D hDpair hDtr z1 z2 z3 p q r s⟩
  · have n0:D 0 0≠0 := by simpa [D,eval0] using (hn a).mp ha
    have n1:D 1 1≠0 := by simpa [D,eval1] using (hn b).mp hb
    have z2:D 2 2=0 := by simpa [D,eval2] using (hz' c).mp hc
    have z3:D 3 3=0 := by simpa [D,eval3] using (hz' d).mp hd
    have p:D 0 2≠0 := by simpa [D,eval0,eval2,eac] using hCycle a
    have q:D 2 3≠0 := by simpa [D,eval2,eval3,ecd] using hCycle c
    have r:D 3 1≠0 := by simpa [D,eval3,eval1,edb] using hCycle d
    have s:D 1 0≠0 := by simpa [D,eval1,eval0,eba] using hCycle b
    have n01 := (cross_nonzero_of_traced_pair n0 n1 (hDpair 0 1)).1
    exact Or.inr ⟨D 0 0,D 0 1,D 1 0,D 1 1,D 0 2,D 2 3,D 3 1,
      n0,n01,s,n1,p,q,r,pairTerm_eq_cross (hDpair 0 1),
      two_shape D hDpair hDtr n0 n1 z2 z3 p q r s⟩

end
end SafeSerialFour.ActiveFourShape

#print axioms SafeSerialFour.ActiveFourShape.canonical
