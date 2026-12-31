import SerialFour.CharThree.ActiveFourConditions
import SerialFour.LocalEndpoint
import SerialFour.LocalMono
open Matrix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
open Classical
variable {K J :Type} [Field K] [Fintype J] [DecidableEq J]
/-- The actual complementary minors supply the perfect matching whenever
each of the remaining donors retains an active coordinate. -/
theorem endpoint_matching_of_local
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K)
    (f:Fin 4↪J) (hA:(A.submatrix id f).det≠0) (hB:(B.submatrix f id).det≠0)
    (hLocal : ∀ i j : Fin 4,
      (omitA3 A f i j).det ≠ 0 → (omitB3 B f i j).det ≠ 0 →
      NoLocalReach (omitA3 A f i j) (omitB3 B f i j))
    (hPerfect : ∀ C D : Matrix (Fin 3) (Fin 3) K,
      C.det ≠ 0 → D.det ≠ 0 → NoLocalReach C D →
      (∀ k,∃ s,C s k*D k s≠0) →
      ∃ p : Equiv.Perm (Fin 3), (∀ k,C (p k) k*D k (p k)≠0) ∧
        (∀ i j,i≠j→C (p i) j*D j (p i)=0))
    (i j:Fin 4)
    (hRev:((A.submatrix id f)⁻¹ j i)*((B.submatrix f id)⁻¹ i j)≠0)
    (hret:∀ k:Fin 4,k≠j→∃ s:Fin 4,s≠i∧A s (f k)*B (f k) s≠0) :
    (∀ k:Fin 4,k≠j→∀ s t:Fin 4,s≠i → t≠i→
      A s (f k)*B (f k) s≠0 → A t (f k)*B (f k) t≠0 → s=t)∧
    (∀ s:Fin 4,s≠i→∀ k l:Fin 4,k≠j → l≠j→
      A s (f k)*B (f k) s≠0 → A s (f l)*B (f l) s≠0 → k=l) := by
  obtain ⟨ha,hb⟩:=(inverse_pair_ne_zero_iff A B f hA hB i j).mp (mul_ne_zero_iff.mp hRev)
  have hNo:=hLocal i j ha hb
  have hAct:∀ k:Fin 3,∃ s:Fin 3,omitA3 A f i j s k*omitB3 B f i j k s≠0 := by
    intro k
    obtain ⟨s,hs,hact⟩:=hret (j.succAbove k) (Fin.succAbove_ne _ _)
    obtain ⟨s',he⟩:=Fin.exists_succAbove_eq hs
    exact ⟨s',by simpa [omitA3,omitB3,he] using hact⟩
  obtain ⟨p,hdiag,hoff⟩:=hPerfect (omitA3 A f i j) (omitB3 B f i j) ha hb hNo hAct
  have loc (s k:Fin 3) (hs:omitA3 A f i j s k*omitB3 B f i j k s≠0) : s=p k := by
    let l:=p.symm s
    have el:p l=s:=p.apply_symm_apply s
    by_contra hn
    have hne:l≠k:=fun he=>hn (el.symm.trans (congrArg p he))
    exact hs (el ▸ hoff l k hne)
  constructor
  · intro k hk s t hs ht has hat
    obtain ⟨k',ek⟩:=Fin.exists_succAbove_eq hk
    obtain ⟨s',es⟩:=Fin.exists_succAbove_eq hs
    obtain ⟨t',et⟩:=Fin.exists_succAbove_eq ht
    have Hs:=loc s' k' (by simpa [omitA3,omitB3,ek,es] using has)
    have Ht:=loc t' k' (by simpa [omitA3,omitB3,ek,et] using hat)
    exact es.symm.trans ((congrArg i.succAbove (Hs.trans Ht.symm)).trans et)
  · intro s hs k l hk hl has hal
    obtain ⟨s',es⟩:=Fin.exists_succAbove_eq hs
    obtain ⟨k',ek⟩:=Fin.exists_succAbove_eq hk
    obtain ⟨l',el⟩:=Fin.exists_succAbove_eq hl
    have Hk:=loc s' k' (by simpa [omitA3,omitB3,es,ek] using has)
    have Hl:=loc s' l' (by simpa [omitA3,omitB3,es,el] using hal)
    exact ek.symm.trans ((congrArg j.succAbove (p.injective (Hk.symm.trans Hl))).trans el)


#print axioms endpoint_matching_of_local
end
end SerialFour.CharThree
