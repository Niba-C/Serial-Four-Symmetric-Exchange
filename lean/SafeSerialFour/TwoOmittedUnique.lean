import SafeSerialFour.SafeCharFour
import SafeSerialFour.TwoOmitted

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem det3_two_columns_not_zero_two_rows [SafeCharFour K]
    (M : Matrix (Fin 3) (Fin 3) K) (hm : M.det≠0)
    {a b p q : Fin 3} (ab : a≠b) (pq : p≠q)
    (ap : M a p=0) (aq : M a q=0) (bp : M b p=0) (bq : M b q=0) : False := by
  obtain ⟨c,ac,bc⟩ := exists_third3 a b ab
  obtain ⟨g,pg,qg⟩ := exists_third3 p q pq
  apply det_reorder3_ne M hm ab ac bc pq pg qg
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply,ap,aq,bp,bq]

theorem omit_inactive_away
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {f : Fin 4 ↪ J} {r d : Fin 4} {p : Fin 3}
    (ip : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0) :
    ∀ u≠r,A u (f (d.succAbove p))*B (f (d.succAbove p)) u=0 := by
  intro u ur
  obtain ⟨t,e⟩ := Fin.exists_succAbove_eq ur
  simpa [omitA3,omitB3,Matrix.submatrix_apply,e] using ip t

/-- If two omitted active labels have the same omitted center, another
feasible row triple is impossible. This uses the actual same-center
shape on the alternate chart and the genuine two-label Gram identity;
no assumption about the third donor is needed. -/
theorem minimum_two_omitted_unique [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    {p q : Fin 3} (pq : p≠q)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (inQ : ∀ t,omitA3 A f r d t q*omitB3 B f r d q t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    (oq : A r (f (d.succAbove q))*B (f (d.succAbove q)) r≠0) :
    ∀ u : Fin 4,u≠r→¬((omitA3 A f u d).det≠0 ∧ (omitB3 B f u d).det≠0) := by
  intro u ur alt
  let X := omitA3 A f u d
  let Y := omitB3 B f u d
  let P := f (d.succAbove p)
  let Q := f (d.succAbove q)
  have no : NoLocalReach X Y := no_localReach_of_endpoint A B (minimum_noFlag A B hMin)
    f hA hB u d alt.1 alt.2
  obtain ⟨c,cr⟩ := Fin.exists_succAbove_eq (Ne.symm ur)
  obtain ⟨i,j,hci,hcj,hij⟩ := exists_other_labels3 c
  obtain ⟨g,pg,qg⟩ := exists_third3 p q pq
  have cp : X c p*Y p c≠0 := by
    change A (u.succAbove c) P*B P (u.succAbove c)≠0
    rw [cr]; exact op
  have cq : X c q*Y q c≠0 := by
    change A (u.succAbove c) Q*B Q (u.succAbove c)≠0
    rw [cr]; exact oq
  have awayP (t : Fin 3) (tc : c≠t) : X t p*Y p t=0 := by
    apply omit_inactive_away inP
    intro e
    exact tc (Fin.succAbove_right_injective (cr.trans e.symm))
  have awayQ (t : Fin 3) (tc : c≠t) : X t q*Y q t=0 := by
    apply omit_inactive_away inQ
    intro e
    exact tc (Fin.succAbove_right_injective (cr.trans e.symm))
  have solve {i j : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
      (S : SameCenterShape X Y c i j p q g) : False := by
    have jr : u.succAbove j≠r := fun e=>hcj (Fin.succAbove_right_injective (cr.trans e.symm))
    have ir : u.succAbove i≠r := fun e=>hci (Fin.succAbove_right_injective (cr.trans e.symm))
    obtain ⟨a,au⟩ := Fin.exists_succAbove_eq ur
    obtain ⟨b,bj⟩ := Fin.exists_succAbove_eq jr
    obtain ⟨c',ci⟩ := Fin.exists_succAbove_eq ir
    have ab : a≠b := by
      intro e
      exact Fin.succAbove_ne u j (bj.symm.trans ((congrArg r.succAbove e.symm).trans au))
    have ac : a≠c' := by
      intro e
      exact Fin.succAbove_ne u i (ci.symm.trans ((congrArg r.succAbove e.symm).trans au))
    have aU : A u P≠0∨A u Q≠0 := by
      by_contra! z
      apply det3_two_columns_not_zero_two_rows (omitA3 A f r d) la ab pq
      · simpa [omitA3,Matrix.submatrix_apply,au] using z.1
      · simpa [omitA3,Matrix.submatrix_apply,au] using z.2
      · change A (r.succAbove b) P=0
        rw [bj]; exact S.A_jg
      · change A (r.succAbove b) Q=0
        rw [bj]; exact S.A_jh
    have bU : B P u≠0∨B Q u≠0 := by
      by_contra! z
      apply det3_two_columns_not_zero_two_rows (omitB3 B f r d).transpose
        (by simpa using lb) ac pq
      · simpa [omitB3,Matrix.submatrix_apply,Matrix.transpose_apply,au] using z.1
      · simpa [omitB3,Matrix.submatrix_apply,Matrix.transpose_apply,au] using z.2
      · change B P (r.succAbove c')=0
        rw [ci]; exact S.B_gi
      · change B Q (r.succAbove c')=0
        rw [ci]; exact S.B_hi
    have ipu : A u P*B P u=0 := omit_inactive_away inP u ur
    have iqu : A u Q*B Q u=0 := omit_inactive_away inQ u ur
    have pp := trace_omit_inactive A B f r d p inP
    have qq := trace_omit_inactive A B f r d q inQ
    have pqval : (B*A) P Q=B P u*A u Q+B P r*A r Q := by
      rw [gram_omit_three A B f u d p q c i j hci hcj hij]
      change B P u*A u Q+(Y p c*X c q+Y p i*X i q+Y p j*X j q)=_
      have bc : Y p c=B P r := by change B P (u.succAbove c)=_; rw [cr]
      have ac' : X c q=A r Q := by change A (u.succAbove c) Q=_; rw [cr]
      rw [bc,ac',S.B_gi,S.A_jh]
      ring
    have qpval : (B*A) Q P=B Q u*A u P+B Q r*A r P := by
      rw [gram_omit_three A B f u d q p c i j hci hcj hij]
      change B Q u*A u P+(Y q c*X c p+Y q i*X i p+Y q j*X j p)=_
      have bc : Y q c=B Q r := by change B Q (u.succAbove c)=_; rw [cr]
      have ac' : X c p=A r P := by change A (u.succAbove c) P=_; rw [cr]
      rw [bc,ac',S.B_hi,S.A_jg]
      ring
    have pp' : (B*A) P P=B P r*A r P := pp
    have qq' : (B*A) Q Q=B Q r*A r Q := qq
    have pt : (B*A) P P≠0 := by rw [pp']; exact mul_ne_zero (mul_ne_zero_iff.mp op).2 (mul_ne_zero_iff.mp op).1
    have qt : (B*A) Q Q≠0 := by rw [qq']; exact mul_ne_zero (mul_ne_zero_iff.mp oq).2 (mul_ne_zero_iff.mp oq).1
    have pair := minimum_trace_pair_zero A B hMin P Q pt qt
    unfold pairTerm at pair
    rw [pp',qq',pqval,qpval] at pair
    rcases aU with ap|aq
    · have bp := (mul_eq_zero.mp ipu).resolve_left ap
      have bq := bU.resolve_left (not_not.mpr bp)
      have aq := (mul_eq_zero.mp iqu).resolve_right bq
      rw [bp,aq,zero_mul] at pair
      have nn := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp op).2
        (mul_ne_zero_iff.mp oq).1) bq) ap
      apply nn
      linear_combination -pair
    · have bq := (mul_eq_zero.mp iqu).resolve_left aq
      have bp := bU.resolve_right (not_not.mpr bq)
      have ap := (mul_eq_zero.mp ipu).resolve_right bp
      rw [bq,ap,zero_mul] at pair
      have nn := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp oq).2
        (mul_ne_zero_iff.mp op).1) bp) aq
      apply nn
      linear_combination -pair
  rcases local_same_center_shape X Y alt.1 alt.2 no hci hcj hij pq pg qg cp cq
      (awayP i hci) (awayQ i hci) (awayP j hcj) (awayQ j hcj) with sh|sh
  · exact solve hci hcj hij sh
  · exact solve hcj hci hij.symm sh

theorem minimum_two_omitted_principal3_unconditional [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    {g p q : Fin 3} (gp : g≠p) (gq : g≠q) (pq : p≠q)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (inQ : ∀ t,omitA3 A f r d t q*omitB3 B f r d q t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    (oq : A r (f (d.succAbove q))*B (f (d.succAbove q)) r≠0)
    (act : ∃ u : Fin 4,A u (f (d.succAbove g))*B (f (d.succAbove g)) u≠0) :
    tripleTerm (B*A) (f (d.succAbove g)) (f (d.succAbove p)) (f (d.succAbove q))=0 :=
  minimum_two_omitted_principal3_zero A B hMin f r d hA hB la lb gp gq pq inP inQ op oq act
    (minimum_two_omitted_unique A B hMin f r d hA hB la lb pq inP inQ op oq)

end
end SafeSerialFour
#print axioms SafeSerialFour.minimum_two_omitted_unique
#print axioms SafeSerialFour.minimum_two_omitted_principal3_unconditional
