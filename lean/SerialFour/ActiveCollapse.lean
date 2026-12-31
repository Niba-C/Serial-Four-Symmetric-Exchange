import SerialFour.FinalPartner
import SerialFour.TracedRank
import SerialFour.PrincipalCycle
import SerialFour.CharThreeScalar
import SerialFour.PermSupportDet

set_option maxHeartbeats 2000000

open Matrix
open scoped BigOperators Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def activeSet : Finset J := by
  classical
  exact Finset.univ.filter (IsActive A B)

@[simp] theorem mem_activeSet (d : J) : d∈activeSet A B ↔ IsActive A B d := by
  classical
  simp [activeSet]

/-- Convert literal active 2,3,4-face identities into all actual
principal determinants of size at least two. Larger faces vanish by
the already verified rank-four bound. -/
theorem minimum_active_principals_zero [CharP K 3] (hMin : MinimumFailure A B)
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0)
    (hFour : ∀ (f : Fin 4↪J), (∀ i,IsActive A B (f i)) → ((B*A).submatrix f f).det=0) :
    ∀ S : Finset J,S⊆activeSet A B→2≤S.card→(principal (B*A) S).det=0 := by
  apply active_principals_zero_of_layers A B (activeSet A B)
  intro S hs hlo hhi
  have hAct (i : ↥S) : IsActive A B i.val := (mem_activeSet A B i.val).mp (hs i.property)
  have hcases : S.card=2∨S.card=3∨S.card=4 := by omega
  rcases hcases with hc|hc|hc
  · let e : Fin 2≃↥S := (finCongr hc.symm).trans S.equivFin.symm
    let f : Fin 2↪J := e.toEmbedding.trans (Function.Embedding.subtype _)
    have he := Matrix.det_submatrix_equiv_self e (principal (B*A) S)
    change ((B*A).submatrix f f).det=(principal (B*A) S).det at he
    have h0 : IsActive A B (f 0) := hAct (e 0)
    have h1 : IsActive A B (f 1) := hAct (e 1)
    have hp := senior_pair_zero_of_noFlag A B hMin.1 (minimum_noFlag A B hMin) h0 h1
    rw [←he,Matrix.det_fin_two]
    change pairTerm (B*A) (f 0) (f 1)=0
    exact hp
  · let e : Fin 3≃↥S := (finCongr hc.symm).trans S.equivFin.symm
    let f : Fin 3↪J := e.toEmbedding.trans (Function.Embedding.subtype _)
    have he := Matrix.det_submatrix_equiv_self e (principal (B*A) S)
    change ((B*A).submatrix f f).det=(principal (B*A) S).det at he
    have hf : (B*A).submatrix f f = (B*A).submatrix (![f 0,f 1,f 2] : Fin 3→J) ![f 0,f 1,f 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [←he,hf,tripleTerm_det]
    exact hTriple _ _ _ (hAct (e 0)) (hAct (e 1)) (hAct (e 2))
  · let e : Fin 4≃↥S := (finCongr hc.symm).trans S.equivFin.symm
    let f : Fin 4↪J := e.toEmbedding.trans (Function.Embedding.subtype _)
    have he := Matrix.det_submatrix_equiv_self e (principal (B*A) S)
    change ((B*A).submatrix f f).det=(principal (B*A) S).det at he
    rw [←he]
    exact hFour f (fun i=>hAct (e i))

abbrev OLabels := {d : J // (B*A) d d=0 ∧ IsActive A B d}

def collapsedEdge : Option (OLabels A B)→Option (OLabels A B)→Prop
  | none,none=>False
  | some g,some h=>(B*A) g.val h.val≠0
  | none,some h=>∃ g,(B*A) g g≠0 ∧ (B*A) g h.val≠0
  | some g,none=>∃ h,(B*A) h h≠0 ∧ (B*A) g.val h≠0

theorem collapsed_loopless (x : Option (OLabels A B)) :
    ¬collapsedEdge A B x x := by
  cases x with
  | none=>simp [collapsedEdge]
  | some d=>exact fun hn=>hn d.property.1

/-- If O is nonempty, at least one nonempty finite subrelation is closed
under successors or predecessors. All O vertices have a predecessor
and successor by the four actual source/sink exclusions. If the single
traced vertex has any successor, the whole quotient has successors;
otherwise the O-only part has predecessors. -/
theorem collapsed_permSupport_exists [CharP K 3] (hMin : MinimumFailure A B)
    (hNotSink : ∀ d : J, (B*A) d d=0 → (∃ i : Fin 4,A i d*B d i≠0) →
      ¬(∀ e : J,(∃ i : Fin 4,A i e*B e i≠0)→(B*A) d e=0))
    (hNotSource : ∀ d : J, (B*A) d d=0 → (∃ i : Fin 4,A i d*B d i≠0) →
      ¬(∀ e : J,(∃ i : Fin 4,A i e*B e i≠0)→(B*A) e d=0))
    (hO : Nonempty (OLabels A B)) : Nonempty (PermSupport (collapsedEdge A B)) := by
  classical
  letI : Fintype (OLabels A B) := Fintype.ofFinite _
  have hOut (d : OLabels A B) : ∃ e,collapsedEdge A B (some d) e := by
    by_contra hn
    push_neg at hn
    apply hNotSink d.val d.property.1
      (by obtain ⟨i,hi,hj⟩:=d.property.2; exact ⟨i,mul_ne_zero hi hj⟩)
    intro e he
    by_contra hne
    by_cases ht : (B*A) e e=0
    · apply hn (some ⟨e,ht,by obtain ⟨i,hi⟩:=he; exact ⟨i,(mul_ne_zero_iff.mp hi).1,(mul_ne_zero_iff.mp hi).2⟩⟩)
      exact hne
    · exact hn none ⟨e,ht,hne⟩
  have hIn (d : OLabels A B) : ∃ e,collapsedEdge A B e (some d) := by
    by_contra hn
    push_neg at hn
    apply hNotSource d.val d.property.1
      (by obtain ⟨i,hi,hj⟩:=d.property.2; exact ⟨i,mul_ne_zero hi hj⟩)
    intro e he
    by_contra hne
    by_cases ht : (B*A) e e=0
    · apply hn (some ⟨e,ht,by obtain ⟨i,hi⟩:=he; exact ⟨i,(mul_ne_zero_iff.mp hi).1,(mul_ne_zero_iff.mp hi).2⟩⟩)
      exact hne
    · exact hn none ⟨e,ht,hne⟩
  by_cases hNone : ∃ e,collapsedEdge A B none e
  · apply permSupport_of_outClosed
    refine ⟨Finset.univ,⟨none,Finset.mem_univ _⟩,?_⟩
    intro d _
    cases d with
    | none=> obtain ⟨e,he⟩:=hNone; exact ⟨e,Finset.mem_univ _,he⟩
    | some d=> obtain ⟨e,he⟩:=hOut d; exact ⟨e,Finset.mem_univ _,he⟩
  · push_neg at hNone
    apply permSupport_of_inClosed
    let S : Finset (Option (OLabels A B)) := Finset.univ.erase none
    obtain ⟨d⟩ := hO
    refine ⟨S,⟨some d,by simp [S]⟩,?_⟩
    intro x hx
    cases x with
    | none=>exact False.elim (by simpa [S] using hx)
    | some d=>
      obtain ⟨e,he⟩ := hIn d
      cases e with
      | none=>exact False.elim (hNone (some d) he)
      | some e=>exact ⟨some e,by simp [S],he⟩

/-- The traced block is nonempty because the trace of BA is four. -/
theorem exists_traced [CharP K 3] (hMin : MinimumFailure A B) :
    ∃ g : J,(B*A) g g≠0 := by
  have ht := gram_trace A B hMin.1
  by_contra hn
  push_neg at hn
  rw [show (B*A).trace=0 by exact Finset.sum_eq_zero (fun d _=>hn d)] at ht
  exact (CharThree.four_ne (K:=K)) ht.symm

end
end SerialFour
