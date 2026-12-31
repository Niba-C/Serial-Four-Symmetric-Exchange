import SafeSerialFour.SafeCharFour
import SafeSerialFour.OmittedPivotShape

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem sum3_order (v : Fin 3→K) (c i j : Fin 3) (hci : c≠i) (hcj : c≠j) (hij : i≠j) :
    (∑ t : Fin 3,v t)=v c+v i+v j := by
  rw [Fin.sum_univ_three]
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp_all <;> ring

theorem gram_omit_sum (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (r d : Fin 4) (p q : Fin 3) :
    (B*A) (f (d.succAbove p)) (f (d.succAbove q)) =
      B (f (d.succAbove p)) r*A r (f (d.succAbove q)) +
      ∑ t : Fin 3,omitB3 B f r d p t*omitA3 A f r d t q := by
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ r]
  rfl

theorem gram_omit_three (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (r d : Fin 4) (p q c i j : Fin 3)
    (hci : c≠i) (hcj : c≠j) (hij : i≠j) :
    (B*A) (f (d.succAbove p)) (f (d.succAbove q)) =
      B (f (d.succAbove p)) r*A r (f (d.succAbove q)) +
      (omitB3 B f r d p c*omitA3 A f r d c q +
       omitB3 B f r d p i*omitA3 A f r d i q +
       omitB3 B f r d p j*omitA3 A f r d j q) := by
  rw [gram_omit_sum,sum3_order _ c i j hci hcj hij]

theorem trace_omit_inactive (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (r d : Fin 4) (p : Fin 3)
    (inP : ∀ t,omitA3 A f r d t p*omitB3 B f r d p t=0) :
    (B*A) (f (d.succAbove p)) (f (d.succAbove p)) =
      B (f (d.succAbove p)) r*A r (f (d.succAbove p)) := by
  rw [gram_omit_sum]
  have zero : (∑ t : Fin 3,omitB3 B f r d p t*omitA3 A f r d t p)=0 := by
    apply Fintype.sum_eq_zero
    intro t
    simpa [mul_comm] using inP t
  rw [zero,add_zero]

theorem minimum_pair_zero_with_trace [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {g p : J} (tp : (B*A) p p≠0) (ga : ∃ i,A i g*B g i≠0) :
    pairTerm (B*A) g p=0 := by
  by_cases tg : (B*A) g g=0
  · exact minimum_zero_trace_active_all_pair_zero A B hMin g tg ga p
  · exact minimum_trace_pair_zero A B hMin g p tg tp

theorem omitted_local_pure_away
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {f : Fin 4 ↪ J} {r d : Fin 4} {g c i j : Fin 3}
    (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (ai : omitA3 A f r d i g=0) (aj : omitA3 A f r d j g=0) :
    ∀ u : Fin 4,u≠r→u≠r.succAbove c→A u (f (d.succAbove g))=0 := by
  intro u ur uc
  obtain ⟨t,et⟩ := Fin.exists_succAbove_eq ur
  rcases fin3_exhaust c i j hci hcj hij t with e|e|e
  · exact False.elim (uc (et.symm.trans (congrArg r.succAbove e)))
  · have ee : r.succAbove i=u := e ▸ et
    exact ee ▸ (show A (r.succAbove i) (f (d.succAbove g))=0 from ai)
  · have ee : r.succAbove j=u := e ▸ et
    exact ee ▸ (show A (r.succAbove j) (f (d.succAbove g))=0 from aj)

theorem omitted_local_pureB_away
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {f : Fin 4 ↪ J} {r d : Fin 4} {g c i j : Fin 3}
    (hci : c≠i) (hcj : c≠j) (hij : i≠j)
    (bi : omitB3 B f r d g i=0) (bj : omitB3 B f r d g j=0) :
    ∀ u : Fin 4,u≠r→u≠r.succAbove c→B (f (d.succAbove g)) u=0 := by
  intro u ur uc
  obtain ⟨t,et⟩ := Fin.exists_succAbove_eq ur
  rcases fin3_exhaust c i j hci hcj hij t with e|e|e
  · exact False.elim (uc (et.symm.trans (congrArg r.succAbove e)))
  · have ee : r.succAbove i=u := e ▸ et
    exact ee ▸ (show B (f (d.succAbove g)) (r.succAbove i)=0 from bi)
  · have ee : r.succAbove j=u := e ▸ et
    exact ee ▸ (show B (f (d.succAbove g)) (r.succAbove j)=0 from bj)

end
end SafeSerialFour
