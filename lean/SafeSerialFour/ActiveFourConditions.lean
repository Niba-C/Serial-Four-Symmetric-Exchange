import SafeSerialFour.SafeCharFour
import SafeSerialFour.ActiveFourMasksTwo
import SafeSerialFour.ActiveFourPrefix

open Matrix SafeSerialFour.ActiveFourCert SafeSerialFour.ActiveFourShape SafeSerialFour.ActiveFourMasks SafeSerialFour.ActiveFourPrefix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
open Classical
variable {K J:Type} [Field K] [SafeCharFour K] [Fintype J] [DecidableEq J]

/-- Support of one actual vector, and paired activity. -/
def supp4 (x:Fin 4 → K) : Finset (Fin 4) := Finset.univ.filter (fun i=>x i≠0)
def act4 (x y:Fin 4 → K) : Finset (Fin 4) := Finset.univ.filter (fun i=>x i*y i≠0)

theorem supp_ge_two (x:Fin 4 → K) {i j:Fin 4} (hne:i≠j)
    (hi:x i≠0) (hj:x j≠0) : 2≤(supp4 x).card := by
  have hs:({i,j}:Finset (Fin 4))⊆supp4 x := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · simp [supp4,hi]
    · simp [supp4,hj]
  have h:=Finset.card_le_card hs
  simpa [hne] using h

theorem supp_le_three (x:Fin 4 → K) (h:∃ i,x i=0) : (supp4 x).card≤3 := by
  obtain ⟨i,hi⟩:=h
  have hs:supp4 x⊆Finset.univ.erase i := by
    intro j hj
    have hne:x j≠0:=by simpa [supp4] using hj
    exact Finset.mem_erase.mpr ⟨fun eq=>hne (eq.symm ▸ hi),Finset.mem_univ _⟩
  have bd:=Finset.card_le_card hs
  simpa using bd

theorem supp_ge_three (x:Fin 4 → K) {i j k:Fin 4} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hi:x i≠0) (hj:x j≠0) (hk:x k≠0) : 3≤(supp4 x).card := by
  have hs:({i,j,k}:Finset (Fin 4))⊆supp4 x := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simp [supp4,hi]
    · simp [supp4,hj]
    · simp [supp4,hk]
  have h:=Finset.card_le_card hs
  simpa [hij,hik,hjk] using h

theorem act_single (x y:Fin 4 → K) (i:Fin 4) (ha:x i*y i≠0)
    (hall:∀ j,x j*y j≠0 → j=i) : (act4 x y).card=1 := by
  have he:act4 x y={i}:=by
    ext j
    simp only [act4,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hall j,fun h=>h.symm ▸ ha⟩
  rw [he,Finset.card_singleton]

theorem act_pair (x y:Fin 4 → K) (i j:Fin 4) (hne:i≠j)
    (hi:x i*y i≠0) (hj:x j*y j≠0)
    (hall:∀ k,x k*y k≠0 → k=i∨k=j) : (act4 x y).card=2 := by
  have he:act4 x y={i,j}:=by
    ext k
    simp only [act4,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨hall k,fun h=>h.elim (fun e=>e.symm ▸ hi) (fun e=>e.symm ▸ hj)⟩
  rw [he]
  simp [hne]

/-- Translate the earlier native N/O classification into exact support
cardinal inequalities for every active endpoint donor. -/
theorem minimum_active_support_counts
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K) (hMin:MinimumFailure A B)
    (g:J) (hAct:IsActive A B g) :
    let x:=fun i=>A i g
    let y:=B g
    let f:=(act4 x y).card
    let a:=(supp4 x).card
    let b:=(supp4 y).card
    f≤2∧1≤f∧2≤a∧2≤b∧a≤3∧b≤3∧
      ((B*A) g g=0 → f=2)∧((B*A) g g≠0∧f=2→3≤a∧3≤b) := by
  let x:=fun i=>A i g
  let y:=B g
  obtain ⟨j,hAj,hBj⟩:=hAct
  obtain ⟨⟨i,hi,hAi⟩,⟨k,hk,hBk⟩⟩ := minimum_no_pure_active A B hMin hAj hBj
  have ha:=supp_ge_two x hi hAi hAj
  have hb:=supp_ge_two y hk hBk hBj
  by_cases ht:(B*A) g g=0
  · obtain ⟨r,s,hrs,hr,hs,hall⟩:=minimum_O_two_active A B hMin g ht ⟨j,mul_ne_zero hAj hBj⟩
    have hF:=act_pair x y r s hrs hr hs hall
    have ⟨hAz,hBz⟩:=minimum_O_no_dense A B hMin g ht ⟨j,mul_ne_zero hAj hBj⟩
    exact ⟨hF.le,by change 1≤(act4 x y).card; rw [hF]; decide,
      ha,hb,supp_le_three x hAz,supp_le_three y hBz,
      fun _=>hF,fun h=>(h.1 ht).elim⟩
  · have ⟨hAz,hBz⟩:=minimum_nonzero_trace_no_dense A B hMin g ht
    rcases minimum_nonzero_trace_activity A B hMin g ht with ⟨r,hr,hall⟩|⟨r,s,h,hrs,hr,hs,_,hP,_,_,hall⟩
    · have hF:=act_single x y r hr hall
      refine ⟨hF.le.trans (by decide),by change 1≤(act4 x y).card; rw [hF],
        ha,hb,supp_le_three x hAz,supp_le_three y hBz,fun z=>(ht z).elim,?_⟩
      intro hh
      have h2 : (act4 x y).card=2 := hh.2
      exact False.elim ((by decide : (1:Nat)≠2) (hF.symm.trans h2))
    · have hF:=act_pair x y r s hrs hr hs hall
      obtain ⟨i,j,hij,hir,his,hjr,hjs,hAi,_,_,hBj,_,_,_,_,_⟩:=hP.witness
      have ⟨hAr,hBr⟩:=mul_ne_zero_iff.mp hr
      have ⟨hAs,hBs⟩:=mul_ne_zero_iff.mp hs
      have ha3:=supp_ge_three x hrs hir.symm his.symm hAr hAs hAi
      have hb3:=supp_ge_three y hrs hjr.symm hjs.symm hBr hBs hBj
      exact ⟨hF.le,by change 1≤(act4 x y).card; rw [hF]; decide,
        ha,hb,supp_le_three x hAz,supp_le_three y hBz,
        fun z=>(ht z).elim,fun _=>⟨ha3,hb3⟩⟩

/-- The actual complementary minors supply the perfect matching whenever
each of the remaining donors retains an active coordinate. -/
theorem minimum_endpoint_matching
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K) (hMin:MinimumFailure A B)
    (f:Fin 4↪J) (hA:(A.submatrix id f).det≠0) (hB:(B.submatrix f id).det≠0)
    (i j:Fin 4)
    (hRev:((A.submatrix id f)⁻¹ j i)*((B.submatrix f id)⁻¹ i j)≠0)
    (hret:∀ k:Fin 4,k≠j→∃ s:Fin 4,s≠i∧A s (f k)*B (f k) s≠0) :
    (∀ k:Fin 4,k≠j→∀ s t:Fin 4,s≠i → t≠i→
      A s (f k)*B (f k) s≠0 → A t (f k)*B (f k) t≠0 → s=t)∧
    (∀ s:Fin 4,s≠i→∀ k l:Fin 4,k≠j → l≠j→
      A s (f k)*B (f k) s≠0 → A s (f l)*B (f l) s≠0 → k=l) := by
  obtain ⟨ha,hb⟩:=(inverse_pair_ne_zero_iff A B f hA hB i j).mp (mul_ne_zero_iff.mp hRev)
  have hNo:=no_localReach_of_endpoint A B (minimum_noFlag A B hMin) f hA hB i j ha hb
  have hAct:∀ k:Fin 3,∃ s:Fin 3,omitA3 A f i j s k*omitB3 B f i j k s≠0 := by
    intro k
    obtain ⟨s,hs,hact⟩:=hret (j.succAbove k) (Fin.succAbove_ne _ _)
    obtain ⟨s',he⟩:=Fin.exists_succAbove_eq hs
    exact ⟨s',by simpa [omitA3,omitB3,he] using hact⟩
  obtain ⟨p,hdiag,hoff,_⟩:=local_perfect_matching (omitA3 A f i j) (omitB3 B f i j) ha hb hNo hAct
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

/-- Every prefix-check condition of the finite certificate is derived
from the actual four-donor endpoint. -/
theorem minimum_endpoint_conditions
    (A:Matrix (Fin 4) J K) (B:Matrix J (Fin 4) K) (hMin:MinimumFailure A B)
    (f:Fin 4↪J) (hA:(A.submatrix id f).det≠0) (hB:(B.submatrix f id).det≠0)
    (n:Nat) (hTr:∀ j:Fin 4,j.val<n↔(B*A) (f j) (f j)≠0)
    (hAct:∀ j,IsActive A B (f j)) :
    Conditions n (actualRow (A.submatrix id f) (B.submatrix f id)
      (A.submatrix id f)⁻¹ (B.submatrix f id)⁻¹) := by
  let X:=A.submatrix id f
  let Y:=B.submatrix f id
  let V:=X⁻¹
  let U:=Y⁻¹
  let R:=actualRow X Y V U
  change Conditions n R
  constructor
  · intro j
    have eqF:allCount R (fun r=>fwd r j.val)=(act4 (fun i=>A i (f j)) (B (f j))).card := by
      unfold allCount act4
      congr 1
      ext i
      simp [R,actual_fwd,X,Y,Matrix.submatrix_apply]
    have eqA:allCount R (fun r=>bit r.x j.val)=(supp4 (fun i=>A i (f j))).card := by
      unfold allCount supp4
      congr 1
      ext i
      simp [R,actual_x,X,Matrix.submatrix_apply]
    have eqB:allCount R (fun r=>bit r.b j.val)=(supp4 (B (f j))).card := by
      unfold allCount supp4
      congr 1
      ext i
      simp [R,actual_b,Y,Matrix.submatrix_apply]
    simp only [eqF,eqA,eqB]
    have H:=minimum_active_support_counts A B hMin (f j) (hAct j)
    dsimp at H
    refine ⟨H.1,?_,H.2.2.2.2.1,H.2.2.2.2.2.1,H.2.2.1,H.2.2.2.1,?_⟩
    · by_cases ht:j.val<n
      · simpa [ht] using H.2.1
      · have z:(B*A) (f j) (f j)=0:=by by_contra h; exact ht ((hTr j).mpr h)
        simp [ht,H.2.2.2.2.2.2.1 z]
    · intro h
      exact H.2.2.2.2.2.2.2 ⟨(hTr j).mp h.1,h.2⟩
  · intro i j hr hret
    have revN:V j i*U i j≠0 := (actual_rev X Y V U i j).mp hr
    have retain(k:Fin 4)(hk:k≠j) : ∃s:Fin 4,s≠i∧A s (f k)*B (f k) s≠0 := by
      obtain ⟨s,hs,hf⟩ := hret k hk
      exact ⟨s,hs,(actual_fwd X Y V U s k).mp hf⟩
    obtain ⟨h1,h2⟩:=minimum_endpoint_matching A B hMin f hA hB i j revN retain
    exact ⟨fun k hk s t hs ht a b=>h1 k hk s t hs ht
      ((actual_fwd X Y V U s k).mp a) ((actual_fwd X Y V U t k).mp b),
      fun s hs k l hk hl a b=>h2 s hs k l hk hl
      ((actual_fwd X Y V U s k).mp a) ((actual_fwd X Y V U s l).mp b)⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.minimum_endpoint_conditions
