import SafeSerialFour.SafeCharFour
import SafeSerialFour.AllRetain

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

structure OrderedEndpointChart (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (r s k l : Fin 4) (g h p q : J) where
  f : Fin 4↪J
  e : Equiv.Perm (Fin 3)
  f0 : f 0=g
  f1 : f 1=h
  f2 : f 2=p
  f3 : f 3=q
  e0 : l.succAbove (e 0)=r
  e1 : l.succAbove (e 1)=s
  e2 : l.succAbove (e 2)=k
  fullA : (A.submatrix id f).det≠0
  fullB : (B.submatrix f id).det≠0
  localA : (omitA3 A f l 3).det≠0
  localB : (omitB3 B f l 3).det≠0

namespace OrderedEndpointChart
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
  {r s k l : Fin 4} {g h p q : J}
variable (E : OrderedEndpointChart A B r s k l g h p q)

theorem castLabel (i : Fin 3) : E.f ((3 : Fin 4).succAbove i)=(![g,h,p] : Fin 3→J) i := by
  fin_cases i
  · exact E.f0
  · exact E.f1
  · exact E.f2

theorem chartRow (i : Fin 3) : l.succAbove (E.e i)=(![r,s,k] : Fin 3→Fin 4) i := by
  fin_cases i
  · exact E.e0
  · exact E.e1
  · exact E.e2

theorem eq_A : (omitA3 A E.f l 3).submatrix E.e id=A.submatrix ![r,s,k] ![g,h,p] := by
  ext i j
  simp [Matrix.submatrix_apply,omitA3,E.castLabel,E.chartRow]

theorem eq_B : (omitB3 B E.f l 3).submatrix id E.e=B.submatrix ![g,h,p] ![r,s,k] := by
  ext i j
  simp [Matrix.submatrix_apply,omitB3,E.castLabel,E.chartRow]

end OrderedEndpointChart

theorem exists_orderedEndpointChart [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h p) (hFull : PairedFull A B g h p q) :
    Nonempty (OrderedEndpointChart A B r s k l g h p q) := by
  classical
  let f₀ : Fin 4→J := ![g,h,p,q]
  have hf : Function.Injective f₀ := by
    intro i j he
    by_contra hn
    exact hFull.1 (Matrix.det_zero_of_column_eq (M:=A.submatrix id f₀) hn
      (fun k=>by change A k (f₀ i)=A k (f₀ j); rw [he]))
  let f : Fin 4↪J := ⟨f₀,hf⟩
  obtain ⟨r',hr'⟩ := Fin.exists_succAbove_eq hrl
  obtain ⟨s',hs'⟩ := Fin.exists_succAbove_eq hsl
  obtain ⟨k',hk'⟩ := Fin.exists_succAbove_eq hkl
  obtain ⟨e,e0,e1,e2⟩ := exists_perm_three r' s' k'
    (fun he=>hrs (hr'.symm.trans ((congrArg l.succAbove he).trans hs')))
    (fun he=>hrk (hr'.symm.trans ((congrArg l.succAbove he).trans hk')))
    (fun he=>hsk (hs'.symm.trans ((congrArg l.succAbove he).trans hk')))
  have he (i : Fin 3) : l.succAbove (e i)=(![r,s,k] : Fin 3→Fin 4) i := by
    fin_cases i <;> simp [e0,e1,e2,hr',hs',hk']
  have hf' (i : Fin 3) : f ((3 : Fin 4).succAbove i)=(![g,h,p] : Fin 3→J) i := by
    fin_cases i <;> rfl
  have ha : (omitA3 A f l 3).submatrix e id=A.submatrix ![r,s,k] ![g,h,p] := by
    ext i j
    simp [Matrix.submatrix_apply,omitA3,he,hf']
  have hb : (omitB3 B f l 3).submatrix id e=B.submatrix ![g,h,p] ![r,s,k] := by
    ext i j
    simp [Matrix.submatrix_apply,omitB3,he,hf']
  exact ⟨⟨f,e,rfl,rfl,rfl,rfl,he 0,he 1,he 2,hFull.1,hFull.2,
    (row_perm_det_ne_zero _ e).mp (ha.symm ▸ hTriple.1),
    (col_perm_det_ne_zero _ e).mp (hb.symm ▸ hTriple.2)⟩⟩

theorem ordered_noLocalReach [SafeCharFour K] (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h p) (hFull : PairedFull A B g h p q) :
    NoLocalReach (A.submatrix ![r,s,k] ![g,h,p]) (B.submatrix ![g,h,p] ![r,s,k]) := by
  obtain ⟨E⟩ := exists_orderedEndpointChart A B hrs hrk hrl hsk hsl hkl hTriple hFull
  have hNo := no_localReach_of_endpoint A B (minimum_noFlag A B hMin) E.f E.fullA E.fullB l 3 E.localA E.localB
  rw [←E.eq_A,←E.eq_B]
  exact noLocal_relabel hNo E.e (Equiv.refl _)

theorem ordered_all_retain_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    {r s k l : Fin 4} {g h p q : J}
    (hrs : r≠s) (hrk : r≠k) (hrl : r≠l) (hsk : s≠k) (hsl : s≠l) (hkl : k≠l)
    (hTriple : PairedTriple A B r s k g h p) (hFull : PairedFull A B g h p q)
    (hAct : ∀ d : Fin 3,∃ i : Fin 3,
      A ((![r,s,k] : Fin 3→Fin 4) i) ((![g,h,p] : Fin 3→J) d)*
        B ((![g,h,p] : Fin 3→J) d) ((![r,s,k] : Fin 3→Fin 4) i)≠0) : False := by
  obtain ⟨E⟩ := exists_orderedEndpointChart A B hrs hrk hrl hsk hsl hkl hTriple hFull
  apply minimum_all_retain_impossible A B hMin E.f E.fullA E.fullB l E.localA E.localB
  intro d
  obtain ⟨i,hi⟩ := hAct d
  have hcast : (3 : Fin 4).succAbove d=d.castSucc := by fin_cases d <;> rfl
  exact ⟨E.e i,by simpa [←E.castLabel d,←E.chartRow i,hcast] using hi⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.ordered_noLocalReach
#print axioms SafeSerialFour.ordered_all_retain_impossible
