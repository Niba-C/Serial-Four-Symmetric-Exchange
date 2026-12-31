import SafeSerialFour.SafeCharFour
import SafeSerialFour.ActiveTripleFrame

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Precise remaining same-center branch, isolated from the already
verified distinct- and double-retaining cases. -/
def SameCenterResolution (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) : Prop :=
  ∀ {r s k l : Fin 4} {g h d q : J},
    r≠s → r≠k → r≠l → s≠k → s≠l → k≠l → 
    PairedTriple A B r s k g h d → PairedFull A B g h d q → 
    A r g*B g r≠0 → A r h*B h r≠0 → A l d*B d l≠0 → 
    (A s g*B g s=0∧A k g*B g k=0) → 
    (A s h*B h s=0∧A k h*B h k=0) → 
    (A r d*B d r=0∧A s d*B d s=0∧A k d*B d k=0) → 
    (B*A) d d≠0 → tripleTerm (B*A) g h d=0

namespace ActiveTripleEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
variable (E : ActiveTripleEndpoint A B)

theorem retains_at_one_of {g i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hg : E.Retains g) :
    A (E.row i) (E.label g)*B (E.label g) (E.row i)≠0∨
    A (E.row j) (E.label g)*B (E.label g) (E.row j)≠0∨
    A (E.row k) (E.label g)*B (E.label g) (E.row k)≠0 := by
  obtain ⟨r,hr⟩ := hg
  have hall : r=i∨r=j∨r=k := by fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hall with he|he|he
  · exact Or.inl (he ▸ hr)
  · exact Or.inr (Or.inl (he ▸ hr))
  · exact Or.inr (Or.inr (he ▸ hr))

theorem double_retaining_impossible [SafeCharFour K] (hMin : MinimumFailure A B)
    {g h d i j : Fin 3} (hgh : g≠h) (hgd : g≠d) (hhd : h≠d) (hij : i≠j)
    (hgi : A (E.row i) (E.label g)*B (E.label g) (E.row i)≠0)
    (hgj : A (E.row j) (E.label g)*B (E.label g) (E.row j)≠0)
    (hh : E.Retains h) (hd : ¬E.Retains d) : False := by
  obtain ⟨k,hik,hjk⟩ := exists_third3 i j hij
  obtain ⟨hTriple,hFull⟩ := E.ordered hij hik hjk hgh hgd hhd
  exact minimum_double_retain_impossible A B hMin (E.row_ne hij) (E.row_ne hik) (E.row_ne_last i)
    (E.row_ne hjk) (E.row_ne_last j) (E.row_ne_last k) hTriple hFull hgi hgj
    (E.retains_at_one_of hij hik hjk hh) (E.notRetains_active hd)
    ⟨E.notRetains_zero hd i,E.notRetains_zero hd j,E.notRetains_zero hd k⟩

theorem single_omitted_zero [SafeCharFour K] (hMin : MinimumFailure A B)
    (hSame : SameCenterResolution A B) {g h d : Fin 3}
    (hgh : g≠h) (hgd : g≠d) (hhd : h≠d)
    (hg : E.Retains g) (hh : E.Retains h) (hd : ¬E.Retains d) :
    tripleTerm (B*A) (E.label g) (E.label h) (E.label d)=0 := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨j,hj⟩ := hh
  have hi' : ∀ t≠i,A (E.row t) (E.label g)*B (E.label g) (E.row t)=0 := by
    intro t ht
    by_contra hn
    exact E.double_retaining_impossible hMin hgh hgd hhd (Ne.symm ht) hi hn ⟨j,hj⟩ hd
  have hj' : ∀ t≠j,A (E.row t) (E.label h)*B (E.label h) (E.row t)=0 := by
    intro t ht
    by_contra hn
    exact E.double_retaining_impossible hMin (Ne.symm hgh) hhd hgd (Ne.symm ht) hj hn ⟨i,hi⟩ hd
  by_cases he : i=j
  · subst j
    obtain ⟨j,k,hij,hik,hjk⟩ := exists_other_labels3 i
    obtain ⟨hTriple,hFull⟩ := E.ordered hij hik hjk hgh hgd hhd
    exact hSame (E.row_ne hij) (E.row_ne hik) (E.row_ne_last i)
      (E.row_ne hjk) (E.row_ne_last j) (E.row_ne_last k) hTriple hFull hi hj
      (E.notRetains_active hd) ⟨hi' j (Ne.symm hij),hi' k (Ne.symm hik)⟩
      ⟨hj' j (Ne.symm hij),hj' k (Ne.symm hik)⟩
      ⟨E.notRetains_zero hd i,E.notRetains_zero hd j,E.notRetains_zero hd k⟩
      (E.notRetains_trace hd)
  · obtain ⟨k,hik,hjk⟩ := exists_third3 i j he
    obtain ⟨hTriple,hFull⟩ := E.ordered he hik hjk hgh hgd hhd
    exact False.elim (minimum_distinct_retain_impossible A B hMin (E.row_ne he) (E.row_ne hik)
      (E.row_ne_last i) (E.row_ne hjk) (E.row_ne_last j) (E.row_ne_last k) hTriple hFull hi hj
      (E.notRetains_active hd) (hi' j (Ne.symm he)) (hj' i he)
      ⟨E.notRetains_zero hd i,E.notRetains_zero hd j,E.notRetains_zero hd k⟩ (E.notRetains_trace hd))

end ActiveTripleEndpoint
end
end SafeSerialFour

#print axioms SafeSerialFour.ActiveTripleEndpoint.single_omitted_zero
