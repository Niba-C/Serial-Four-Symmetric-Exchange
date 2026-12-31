import SafeSerialFour.SafeCharFour
import SafeSerialFour.N2FinalActive

open Matrix
namespace SafeSerialFour.N2Final
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

theorem full_swap_middle [SafeCharFour K] {g p d e : J}
    (hp : PairedFull A B g p d e) : PairedFull A B g d p e := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have ha : (A.submatrix id ![g,p,d,e]).submatrix id σ=A.submatrix id ![g,d,p,e] := by
    ext i j
    fin_cases j <;> rfl
  have hb : (B.submatrix ![g,p,d,e] id).submatrix σ id=B.submatrix ![g,d,p,e] id := by
    ext i j
    fin_cases i <;> rfl
  exact ⟨ha ▸ (col_perm_det_ne_zero _ σ).mpr hp.1,hb ▸ (row_perm_det_ne_zero _ σ).mpr hp.2⟩

theorem projected_active_nonusable [SafeCharFour K] (hMin : MinimumFailure A B)
    {g p d : J} {s t : K} (hg : Shape A B g s t) (hp : Opp A B p)
    (hd : IsActive (proA A) (proB B s t) d)
    (hExtra : A 2 d*B d 2≠0 ∨ A 3 d*B d 3≠0) :
    ∀ e,¬Compatible2 (proA A) (proB B s t) d e := by
  intro e he
  have h4 := full_swap_middle A B (projected_pair_full A B hg hp he)
  obtain ⟨i,hiA,hiB⟩ := hd
  let r := smallRow i
  have hr2 : r≠2 := by fin_cases i <;> decide
  have hr3 : r≠3 := by fin_cases i <;> decide
  have hrA : A r g=1 := by fin_cases i; exact hg.a0; exact hg.a1
  have hrB : B g r≠0 := by fin_cases i; simpa [r,smallRow,hg.b0] using hg.s_ne; simpa [r,smallRow,hg.b1] using hg.t_ne
  have hpA : A r p=0 := by fin_cases i; exact hp.a0; exact hp.a1
  have hpB : B p r=0 := by fin_cases i; exact hp.b0; exact hp.b1
  have hAi : A r d-A 2 d≠0 := hiA
  have hBi : B d r-B g r*B d 3≠0 := by
    fin_cases i
    · simpa [r,smallRow,hg.b0] using hiB
    · simpa [r,smallRow,hg.b1] using hiB
  obtain ⟨l,hrl,h2l,h3l⟩ := PairData.exists_fourth r 2 3 hr2 hr3 (by decide)
  have hp1 : A r g*B g r≠0 := by rw [hrA,one_mul]; exact hrB
  have hNo := minimum_noFlag A B hMin
  rcases hExtra with h2|h3
  · have hPair : (framePair A B g d).pairWeight r 2≠0 := by
      unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
      simp only
      rw [hrA,hg.a2,hg.b2]
      simp only [one_mul,mul_one,zero_mul,sub_zero,mul_ne_zero_iff]
      exact ⟨sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hAi)),hrB,(mul_ne_zero_iff.mp h2).2⟩
    have hA : (A.submatrix (![r,2,3] : Fin 3→Fin 4) ![g,d,p]).det= -((A r d-A 2 d)*A 3 p) := by
      rw [Matrix.det_fin_three]
      simp [hrA,hg.a2,hg.a3,hpA,hp.a2]
      ring
    have hB : (B.submatrix (![g,d,p] : Fin 3→J) ![r,2,3]).det=(B d r-B g r*B d 3)*B p 2 := by
      rw [Matrix.det_fin_three]
      simp [hg.b2,hg.b3,hpB,hp.b3]
      ring
    exact hNo (serialFlag_of_chain4 hr2 hr3 hrl (by decide) h2l h3l hp1 hPair
      ⟨hA.symm ▸ neg_ne_zero.mpr (mul_ne_zero hAi hp.a3),hB.symm ▸ mul_ne_zero hBi hp.b2⟩ h4)
  · have hPair : (framePair A B g d).pairWeight r 3≠0 := by
      unfold PairData.pairWeight PairData.minorA PairData.minorB framePair
      simp only
      rw [hrA,hg.a3,hg.b3]
      simp only [one_mul,mul_one,mul_zero,sub_zero,mul_ne_zero_iff]
      exact ⟨(mul_ne_zero_iff.mp h3).1,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hBi))⟩
    have hA : (A.submatrix (![r,3,2] : Fin 3→Fin 4) ![g,d,p]).det=(A r d-A 2 d)*A 3 p := by
      rw [Matrix.det_fin_three]
      simp [hrA,hg.a2,hg.a3,hpA,hp.a2]
      ring
    have hB : (B.submatrix (![g,d,p] : Fin 3→J) ![r,3,2]).det= -((B d r-B g r*B d 3)*B p 2) := by
      rw [Matrix.det_fin_three]
      simp [hg.b2,hg.b3,hpB,hp.b3]
      ring
    exact hNo (serialFlag_of_chain4 hr3 hr2 hrl (by decide) h3l h2l hp1 hPair
      ⟨hA.symm ▸ mul_ne_zero hAi hp.a3,hB.symm ▸ neg_ne_zero.mpr (mul_ne_zero hBi hp.b2)⟩ h4)

theorem active_at_exists (hAB : A*B=1) (i : Fin 4) : ∃ d,A i d*B d i≠0 := by
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M i i) hAB
  change (∑ d : J,A i d*B d i)=(1:Matrix (Fin 4) (Fin 4) K) i i at he
  rw [Matrix.one_apply_eq] at he
  by_contra hn
  push_neg at hn
  rw [Finset.sum_eq_zero (fun d _=>hn d)] at he
  exact one_ne_zero he.symm

/-- The final N2 exclusion in normalized coordinates assuming no O.
Both extra-row traced donors project to nonusable bilateral labels
of the exact identity-two frame. Their actual mutual Gram pairing
then vanishes, contradicting the verified traced pair identity. -/
theorem minimum_shape_N2_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    (hNoO : ∀ d,IsActive A B d→(B*A) d d≠0)
    {g : J} {s t : K} (hg : Shape A B g s t) : False := by
  obtain ⟨p,hp⟩ := exists_opp A B hMin hg
  obtain ⟨h,hh⟩ := active_at_exists A B hMin.1 2
  obtain ⟨y,hy⟩ := active_at_exists A B hMin.1 3
  have hhN := hNoO h ⟨2,(mul_ne_zero_iff.mp hh).1,(mul_ne_zero_iff.mp hh).2⟩
  have hyN := hNoO y ⟨3,(mul_ne_zero_iff.mp hy).1,(mul_ne_zero_iff.mp hy).2⟩
  have hb3 := active2_B3_zero A B hMin hp hh
  have ha2 := active3_A2_zero A B hMin hp hy
  have hhAct := projected_active2 A B hMin (s:=s) (t:=t) hhN hh hb3
  have hyAct := projected_active3 A B hMin hg.s_ne hg.t_ne hyN hy ha2
  have hhNo := projected_active_nonusable A B hMin hg hp hhAct (Or.inl hh)
  have hyNo := projected_active_nonusable A B hMin hg hp hyAct (Or.inr hy)
  obtain ⟨i,hi,_⟩ := hhAct
  obtain ⟨j,_,hj⟩ := hyAct
  have hz := nonusable2_mutual_zero (proA A) (proB B s t) (pro_identity A B hMin.1 s t)
    hhNo hyNo ⟨i,hi⟩ ⟨j,hj⟩
  have hc := (cross_nonzero_of_traced_pair hhN hyN (minimum_trace_pair_zero A B hMin h y hhN hyN)).1
  apply hc
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  rw [Matrix.mul_apply,Fin.sum_univ_two] at hz
  simpa [hb3,ha2] using hz

#print axioms projected_active_nonusable
#print axioms minimum_shape_N2_impossible
end SafeSerialFour.N2Final
