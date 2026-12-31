import SerialFour.CharThreeTranspose
import SerialFour.CharThreeScalar
import SerialFour.OmittedOneFinish

open Matrix
open scoped BigOperators
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem minimum_two_omitted_Aspan [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4)
    (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    (no : NoLocalReach (omitA3 A f r d) (omitB3 B f r d))
    {g p q : Fin 3} (gp : g≠p) (gq : g≠q) (pq : p≠q)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (inQ : ∀ t,omitA3 A f r d t q*omitB3 B f r d q t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    (oq : A r (f (d.succAbove q))*B (f (d.succAbove q)) r≠0)
    (act : ∃ c,omitA3 A f r d c g*omitB3 B f r d g c≠0)
    {t0 : Fin 3} {lmb : K} (ln : lmb≠0)
    (span : ∀ t,A r (f (d.succAbove t))=lmb*omitA3 A f r d t0 t) :
    tripleTerm (B*A) (f (d.succAbove g)) (f (d.succAbove p)) (f (d.succAbove q))=0 := by
  obtain ⟨c,cg⟩ := act
  obtain ⟨i,j,hci,hcj,hij⟩ := exists_other_labels3 c
  let X := omitA3 A f r d
  let Y := omitB3 B f r d
  have ap : X t0 p≠0 := by
    intro hz
    exact (mul_ne_zero_iff.mp op).1 (by
      rw [span p]
      change lmb*X t0 p=0
      rw [hz,mul_zero])
  have aq : X t0 q≠0 := by
    intro hz
    exact (mul_ne_zero_iff.mp oq).1 (by
      rw [span q]
      change lmb*X t0 q=0
      rw [hz,mul_zero])
  have solve {i j : Fin 3} (hci : c≠i) (hcj : c≠j) (hij : i≠j)
      (shape : OmittedPivotShape X Y c i j g p q) :
      tripleTerm (B*A) (f (d.succAbove g)) (f (d.succAbove p)) (f (d.succAbove q))=0 := by
    have eq : t0=c := by
      rcases fin3_exhaust c i j hci hcj hij t0 with rfl|e|e
      · rfl
      · exact False.elim (aq (e.symm ▸ shape.A_iq_zero))
      · exact False.elim (ap (e.symm ▸ shape.A_jp_zero))
    have span' : ∀ t,A r (f (d.succAbove t))=lmb*X c t := by
      intro t
      simpa [eq] using span t
    exact minimum_two_omitted_pivot_A A B hMin f r d hci hcj hij cg inP inQ op oq shape ln span'
  rcases omitted_pivot_shape X Y la lb no hci hcj hij gp gq pq cg inP inQ with sh|sh
  · exact solve hci hcj hij sh
  · exact solve hcj hci hij.symm sh

theorem tripleTerm_transpose (P : Matrix J J K) (g p q : J) :
    tripleTerm P.transpose g p q=tripleTerm P g p q := by
  simp only [tripleTerm,Matrix.transpose_apply]
  ring

/-- All three locally inactive and active on the omitted row contradict
the singleton coefficient axis, entirely before any pivot calculation. -/
theorem all_three_omitted_impossible
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (f : Fin 4 ↪ J)
    (r d : Fin 4) (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    (inact : ∀ t l,omitA3 A f r d t l*omitB3 B f r d l t=0)
    (act : ∀ l,A r (f (d.succAbove l))*B (f (d.succAbove l)) r≠0)
    (span : OmittedSpan A B f r d) : False := by
  rcases omitted_span_singleton span ⟨0,(mul_ne_zero_iff.mp (act 0)).1⟩
      ⟨0,(mul_ne_zero_iff.mp (act 0)).2⟩ with S|S
  · obtain ⟨c,lmb,_,dep⟩ := S
    apply lb (Matrix.det_eq_zero_of_column_eq_zero c ?_)
    intro g
    have n : omitA3 A f r d c g≠0 := by
      intro z
      exact (mul_ne_zero_iff.mp (act g)).1 (by rw [dep g,z,mul_zero])
    exact (mul_eq_zero.mp (inact c g)).resolve_left n
  · obtain ⟨c,lmb,_,dep⟩ := S
    apply la (Matrix.det_eq_zero_of_row_eq_zero c ?_)
    intro g
    have n : omitB3 B f r d g c≠0 := by
      intro z
      exact (mul_ne_zero_iff.mp (act g)).2 (by rw [dep g,z,mul_zero])
    exact (mul_eq_zero.mp (inact c g)).resolve_right n

/-- The actual principal triple vanishes whenever two active donors lose
their sole active coordinate on the omitted row. All alternative row triples
are required to be impossible; callers obtain this from retained matching
or their exact single-omitted case. No restriction on the trace type of the
third active donor is used in the algebra. -/
theorem minimum_two_omitted_principal3_zero [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (f : Fin 4 ↪ J) (r d : Fin 4)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    {g p q : Fin 3} (gp : g≠p) (gq : g≠q) (pq : p≠q)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0)
    (inQ : ∀ t,omitA3 A f r d t q*omitB3 B f r d q t=0)
    (op : A r (f (d.succAbove p))*B (f (d.succAbove p)) r≠0)
    (oq : A r (f (d.succAbove q))*B (f (d.succAbove q)) r≠0)
    (act : ∃ u : Fin 4,A u (f (d.succAbove g))*B (f (d.succAbove g)) u≠0)
    (only : ∀ u : Fin 4,u≠r→¬((omitA3 A f u d).det≠0 ∧ (omitB3 B f u d).det≠0)) :
    tripleTerm (B*A) (f (d.succAbove g)) (f (d.succAbove p)) (f (d.succAbove q))=0 := by
  obtain ⟨S⟩ := omitted_span A B f r d hA hB la lb only
  have no := no_localReach_of_endpoint A B (minimum_noFlag A B hMin) f hA hB r d la lb
  by_cases localAct : ∃ c,omitA3 A f r d c g*omitB3 B f r d g c≠0
  · rcases omitted_span_singleton S ⟨p,(mul_ne_zero_iff.mp op).1⟩
        ⟨p,(mul_ne_zero_iff.mp op).2⟩ with H|H
    · obtain ⟨t,lmb,ln,dep⟩ := H
      exact minimum_two_omitted_Aspan A B hMin f r d la lb no gp gq pq inP inQ op oq localAct ln dep
    · obtain ⟨t,lmb,ln,dep⟩ := H
      have la' : (omitA3 B.transpose f r d).det≠0 := by
        change (omitB3 B f r d).transpose.det≠0
        simpa using lb
      have lb' : (omitB3 A.transpose f r d).det≠0 := by
        change (omitA3 A f r d).transpose.det≠0
        simpa using la
      have no' : NoLocalReach (omitA3 B.transpose f r d) (omitB3 A.transpose f r d) :=
        noLocal_transpose no
      have ir : ∀ t,omitA3 B.transpose f r d t p*omitB3 A.transpose f r d p t=0 := by
        intro t
        change omitB3 B f r d p t*omitA3 A f r d t p=0
        simpa [mul_comm] using inP t
      have is : ∀ t,omitA3 B.transpose f r d t q*omitB3 A.transpose f r d q t=0 := by
        intro t
        change omitB3 B f r d q t*omitA3 A f r d t q=0
        simpa [mul_comm] using inQ t
      have op' : B.transpose r (f (d.succAbove p))*A.transpose (f (d.succAbove p)) r≠0 := by
        simpa [Matrix.transpose_apply,mul_comm] using op
      have oq' : B.transpose r (f (d.succAbove q))*A.transpose (f (d.succAbove q)) r≠0 := by
        simpa [Matrix.transpose_apply,mul_comm] using oq
      obtain ⟨c,cg⟩ := localAct
      have ac' : ∃ c,omitA3 B.transpose f r d c g*omitB3 A.transpose f r d g c≠0 := by
        refine ⟨c,?_⟩
        change omitB3 B f r d g c*omitA3 A f r d c g≠0
        simpa [mul_comm] using cg
      have eq := minimum_two_omitted_Aspan B.transpose A.transpose
        (minimum_transpose A B hMin) f r d la' lb' no' gp gq pq ir is op' oq' ac' ln dep
      rw [←Matrix.transpose_mul,tripleTerm_transpose] at eq
      exact eq
  · exfalso
    have inG : ∀ t,omitA3 A f r d t g*omitB3 B f r d g t=0 := by
      intro t
      by_contra nn
      exact localAct ⟨t,nn⟩
    obtain ⟨u,ua⟩ := act
    have ur : u=r := by
      by_contra ne
      obtain ⟨t,e⟩ := Fin.exists_succAbove_eq ne
      exact ua (by simpa [omitA3,omitB3,Matrix.submatrix_apply,e] using inG t)
    have og : A r (f (d.succAbove g))*B (f (d.succAbove g)) r≠0 := ur ▸ ua
    have allIn : ∀ t l,omitA3 A f r d t l*omitB3 B f r d l t=0 := by
      intro t l
      rcases fin3_exhaust g p q gp gq pq l with e|e|e
      · exact e.symm ▸ inG t
      · exact e.symm ▸ inP t
      · exact e.symm ▸ inQ t
    have allAct : ∀ l,A r (f (d.succAbove l))*B (f (d.succAbove l)) r≠0 := by
      intro l
      rcases fin3_exhaust g p q gp gq pq l with e|e|e
      · exact e.symm ▸ og
      · exact e.symm ▸ op
      · exact e.symm ▸ oq
    exact all_three_omitted_impossible A B f r d la lb allIn allAct S

end
end SerialFour
#print axioms SerialFour.minimum_two_omitted_principal3_zero
