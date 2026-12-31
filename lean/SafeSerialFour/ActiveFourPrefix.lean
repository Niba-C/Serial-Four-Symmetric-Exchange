import SafeSerialFour.ActiveFourCertBase
import SafeSerialFour.DenseO2Finish
import SafeSerialFour.LocalMono

open SafeSerialFour.ActiveFourCert
namespace SafeSerialFour.ActiveFourPrefix
noncomputable section
open Classical

def allCount (r:Fin 4 → Row) (p:Row → Bool) : Nat :=
  (Finset.univ.filter (fun i=>p (r i))).card

/-- Exact finite consequences of actual support classification and
complementary perfect matching; no surrogate realization assumptions. -/
structure Conditions (n:Nat) (r:Fin 4 → Row) : Prop where
  count (j:Fin 4) :
    let f:=allCount r (fun x=>fwd x j.val)
    let a:=allCount r (fun x=>bit x.x j.val)
    let b:=allCount r (fun x=>bit x.b j.val)
    f≤2 ∧ (if j.val<n then 1 else 2)≤f ∧
      a≤3 ∧ b≤3 ∧ 2≤a ∧ 2≤b ∧
      (j.val<n ∧ f=2→3≤a ∧ 3≤b)
  matching (i j:Fin 4) (hrev:rev (r i) j.val=true)
      (hret:∀ k:Fin 4,k≠j→∃ s:Fin 4,s≠i∧fwd (r s) k.val=true) :
      (∀ k:Fin 4,k≠j→∀ s t:Fin 4,s≠i → t≠i→
        fwd (r s) k.val=true → fwd (r t) k.val=true → s=t) ∧
      (∀ s:Fin 4,s≠i→∀ k l:Fin 4,k≠j → l≠j→
        fwd (r s) k.val=true → fwd (r s) l.val=true → k=l)

theorem labels_mem (j:Nat) : j∈labels↔j<4 := by simp [labels]; omega
theorem remain_mem (j k:Nat) : k∈remainLabels j↔k<4∧k≠j := by simp [remainLabels,labels_mem]
theorem labels_nodup : labels.Nodup := by decide
theorem remain_nodup (j:Nat) : (remainLabels j).Nodup := labels_nodup.filter _

theorem cnt_map (r:Fin 4 → Row) (L:List (Fin 4)) (p:Row → Bool) :
    cnt (L.map r) p=(L.filter (fun i=>p (r i))).length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases hp:p (r i) <;> simp [cnt,hp] at ih ⊢ <;> omega

theorem cnt_finset (r:Fin 4 → Row) (L:List (Fin 4)) (hL:L.Nodup) (p:Row → Bool) :
    cnt (L.map r) p=(L.toFinset.filter (fun i=>p (r i))).card := by
  rw [cnt_map,←List.toFinset_filter,List.toFinset_card_of_nodup (hL.filter _)]

theorem cnt_bounds (r:Fin 4 → Row) (L:List (Fin 4)) (hL:L.Nodup) (p:Row → Bool) :
    cnt (L.map r) p≤allCount r p ∧
      allCount r p≤cnt (L.map r) p+(4-L.length) := by
  let S:Finset (Fin 4):=Finset.univ.filter (fun i=>p (r i))
  let T:=L.toFinset.filter (fun i=>p (r i))
  let R:Finset (Fin 4):=Finset.univ\L.toFinset
  have hT:T⊆S:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have hS:S⊆T∪R:=by
    intro i hi
    by_cases h:i∈L.toFinset
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hi).2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
  have hRc:R.card=4-L.length := by
    simp [R,Finset.card_sdiff_of_subset (Finset.subset_univ _),List.toFinset_card_of_nodup hL]
  rw [cnt_finset r L hL p]
  change T.card≤S.card∧S.card≤T.card+(4-L.length)
  exact ⟨Finset.card_le_card hT,by
    have h := (Finset.card_le_card hS).trans (Finset.card_union_le T R)
    rwa [hRc] at h⟩

/-- Erasing a value from the row list can be matched to erasing one of
its actual positions, even if two positions have identical supports. -/
theorem erase_map_position (r:Fin 4 → Row) (L:List (Fin 4)) (hL:L.Nodup)
    (a:Row) (ha:a∈L.map r) :
    ∃ i∈L,r i=a ∧ (L.map r).erase a=(L.erase i).map r := by
  induction L with
  | nil => simp at ha
  | cons i L ih =>
    by_cases h:r i=a
    · exact ⟨i,by simp,h,by simp [h]⟩
    · have hin:a∈L.map r:=by simpa [h,Ne.symm h] using ha
      obtain ⟨k,hk,hka,he⟩ := ih (List.nodup_cons.mp hL).2 hin
      have hik:i≠k:=fun eq=>(List.nodup_cons.mp hL).1 (eq.symm ▸ hk)
      refine ⟨k,by simp [hk],hka,?_⟩
      rw [List.map_cons,List.erase_cons_tail (by simp [h,Ne.symm h]),he,
        List.erase_cons_tail (by simp [hik,Ne.symm hik]),List.map_cons]

theorem countOK_actual {n:Nat} {r:Fin 4 → Row} (H:Conditions n r)
    (L:List (Fin 4)) (hL:L.Nodup) : countOK n (L.map r)=true := by
  unfold countOK
  apply List.all_eq_true.mpr
  intro j hj
  let k:Fin 4:=⟨j,(labels_mem j).mp hj⟩
  have hc := H.count k
  have hf:=cnt_bounds r L hL (fun a=>fwd a j)
  have ha:=cnt_bounds r L hL (fun a=>bit a.x j)
  have hb:=cnt_bounds r L hL (fun a=>bit a.b j)
  change (cnt (L.map r) (fun a=>fwd a j))≤_ ∧ _ at hf
  dsimp at hc
  change _≤2 ∧ (if j<n then 1 else 2)≤_ ∧ _ at hc
  simp only [List.length_map,decide_eq_true_eq,countF,countX,countB]
  have hF2 : cnt (L.map r) (fun a=>fwd a j)≤2 := hf.1.trans hc.1
  refine ⟨hF2,?_ ,ha.1.trans hc.2.2.1,hb.1.trans hc.2.2.2.1,?_,?_,?_⟩
  · exact hc.2.1.trans hf.2
  · exact hc.2.2.2.2.1.trans ha.2
  · exact hc.2.2.2.2.2.1.trans hb.2
  · intro h
    have hfull : allCount r (fun a=>fwd a j)=2 := by
      apply Nat.le_antisymm hc.1
      rw [←h.2]
      exact hf.1
    obtain ⟨ha',hb'⟩ := hc.2.2.2.2.2.2 ⟨h.1,hfull⟩
    exact ⟨ha'.trans ha.2,hb'.trans hb.2⟩

theorem retain_from_count (r:Fin 4 → Row) (i k:Fin 4)
    (h:1≤allCount r (fun a=>fwd a k.val))
    (h2:2≤allCount r (fun a=>fwd a k.val)∨fwd (r i) k.val=false) :
    ∃ s:Fin 4,s≠i∧fwd (r s) k.val=true := by
  by_contra! hn
  let S:Finset (Fin 4):=Finset.univ.filter (fun j=>fwd (r j) k.val)
  have hs:S⊆{i}:=by
    intro s hm
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact hn s hne ((Finset.mem_filter.mp hm).2)
  rcases h2 with h2|h2
  · have hc:=Finset.card_le_card hs
    change 2≤S.card at h2
    simp at hc
    omega
  · have he:S=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs'
      have he:=Finset.mem_singleton.mp (hs hs')
      subst s
      have hh: fwd (r i) k.val=true:=(Finset.mem_filter.mp hs').2
      rw [h2] at hh
      contradiction
    change 1≤S.card at h
    simp [he] at h

theorem unique_count_le_one {T:Finset (Fin 4)} {r:Fin 4 → Row} {k:Nat}
    (hun:∀ s∈T,∀t∈T,fwd (r s) k=true → fwd (r t) k=true → s=t) :
    (T.filter (fun i=>fwd (r i) k)).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro s t hs ht
  exact hun s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2

/-- All the partial matching tests are sound, including the inference
that an O must have an active slot at the omitted row when every other
label is known to retain activity. -/
theorem localOK_actual {n:Nat} {r:Fin 4 → Row} (H:Conditions n r)
    (L:List (Fin 4)) (hL:L.Nodup) (a:Row) (ha:a∈L.map r) (j:Nat) (hj:j∈labels) :
    localOK n (L.map r) a j=true := by
  let k:Fin 4:=⟨j,(labels_mem j).mp hj⟩
  obtain ⟨i,hi,hia,herase⟩ := erase_map_position r L hL a ha
  subst a
  let M:=L.erase i
  have hM:M.Nodup:=hL.erase _
  have hMN (s:Fin 4) (hs:s∈M) : s≠i := by
    exact ((hL.mem_erase_iff).mp hs).1
  have hMsub (s:Fin 4) (hs:s∈M) : s∈L := List.mem_of_mem_erase hs
  rw [localOK,herase]
  change (if rev (r i) j && (remainLabels j).all
    (fun k=>decide (n≤k)|| !(fwd (r i) k)||decide (0<countF (M.map r) k))
    then _ else true)=true
  split
  · rename_i hNeed
    have h0 := Bool.and_eq_true_iff.mp hNeed
    have hRet (l:Fin 4) (hl:l≠k) : ∃ s:Fin 4,s≠i∧fwd (r s) l.val=true := by
      have hLm:l.val∈remainLabels j := (remain_mem j l.val).mpr
        ⟨l.isLt,fun he=>hl (Fin.ext he)⟩
      have B := List.all_eq_true.mp h0.2 l.val hLm
      have c := H.count l
      dsimp at c
      have hLo:1≤allCount r (fun x=>fwd x l.val):=by
        by_cases he:l.val<n <;> simp [he] at c <;> omega
      have B' : n≤l.val ∨ fwd (r i) l.val=false ∨ 0<countF (M.map r) l.val := by
        by_cases hn:n≤l.val
        · exact Or.inl hn
        · cases he:fwd (r i) l.val
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simpa [hn,he] using B))
      rcases B' with B|B|B
      · exact retain_from_count r i l hLo (Or.inl (by simpa [Nat.not_lt.mpr B] using c.2.1))
      · exact retain_from_count r i l hLo (Or.inr B)
      · have hPos:0<(M.toFinset.filter (fun s=>fwd (r s) l.val)).card := by
          rw [←cnt_finset r M hM (fun a=>fwd a l.val)]
          exact B
        obtain ⟨s,hs⟩:=Finset.card_pos.mp hPos
        exact ⟨s,hMN s (List.mem_toFinset.mp (Finset.mem_filter.mp hs).1),(Finset.mem_filter.mp hs).2⟩
    have Match:=H.matching i k h0.1 hRet
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro l hl
      let l':Fin 4:=⟨l,(remain_mem j l).mp hl |>.1⟩
      have hne:l'≠k:=fun he=>(remain_mem j l).mp hl |>.2 (congrArg Fin.val he)
      apply Bool.and_eq_true_iff.mpr
      constructor
      · by_cases Hn:l<n
        · simp [Hn]
        · have hF:fwd (r i) l=true := by
            by_contra hf
            have hf':fwd (r i) l=false:=Bool.eq_false_of_not_eq_true hf
            have Hc:=H.count l'
            dsimp [l'] at Hc
            have H2:2≤allCount r (fun a=>fwd a l):=by simpa [Hn] using Hc.2.1
            have H1:allCount r (fun a=>fwd a l)≤1:=by
              apply unique_count_le_one
              intro s _ t _ hs ht
              have hsi:s≠i:=fun he=>by subst s; rw [hf'] at hs; contradiction
              have hti:t≠i:=fun he=>by subst t; rw [hf'] at ht; contradiction
              exact Match.1 l' hne s t hsi hti hs ht
            omega
          simp [Hn,hF]
      · apply decide_eq_true
        rw [countF,cnt_finset r M hM]
        exact unique_count_le_one (fun s hs t ht=>
          Match.1 l' hne s t (hMN s (List.mem_toFinset.mp hs)) (hMN t (List.mem_toFinset.mp ht)))
    · apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨s,hs,hsx⟩ := List.mem_map.mp hx
      have hsne:=hMN s hs
      subst x
      apply decide_eq_true
      rw [←List.toFinset_card_of_nodup ((remain_nodup j).filter _)]
      apply Finset.card_le_one_iff.mpr
      intro l t hl ht
      have hl':l∈remainLabels j ∧ fwd (r s) l=true := by simpa [List.mem_filter] using hl
      have ht':t∈remainLabels j ∧ fwd (r s) t=true := by simpa [List.mem_filter] using ht
      let l':Fin 4:=⟨l,(remain_mem j l).mp hl'.1 |>.1⟩
      let t':Fin 4:=⟨t,(remain_mem j t).mp ht'.1 |>.1⟩
      have hln:l'≠k:=fun he=>(remain_mem j l).mp hl'.1 |>.2 (congrArg Fin.val he)
      have htn:t'≠k:=fun he=>(remain_mem j t).mp ht'.1 |>.2 (congrArg Fin.val he)
      exact congrArg Fin.val (Match.2 s hsne l' t' hln htn hl'.2 ht'.2)
  · rfl

theorem prefixOK_actual {n:Nat} {r:Fin 4 → Row} (H:Conditions n r)
    (L:List (Fin 4)) (hL:L.Nodup) : prefixOK n (L.map r)=true := by
  unfold prefixOK
  apply Bool.and_eq_true_iff.mpr
  refine ⟨countOK_actual H L hL,?_⟩
  exact List.all_eq_true.mpr (fun a ha=>List.all_eq_true.mpr
    (fun j hj=>localOK_actual H L hL a ha j hj))

end
end SafeSerialFour.ActiveFourPrefix

#print axioms SafeSerialFour.ActiveFourPrefix.prefixOK_actual
