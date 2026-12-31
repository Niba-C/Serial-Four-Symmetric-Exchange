import SerialFour.ActiveLift

open Matrix
namespace SerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

namespace PermSupport
variable (C : PermSupport (collapsedEdge A B))

def splitLift (g h : J) : Option ↥C.S→J
  | none=>h
  | some i=>C.lift A B g i

theorem lift_O_independent (g h : J) (i : ↥C.S) (hi : i.val≠none) :
    C.lift A B g i=C.lift A B h i := by
  cases he : i.val with
  | none=>exact False.elim (hi he)
  | some d=>simp [lift,collapsedLabel,he]

def splitLiftEmb {g h : J} (hg : (B*A) g g≠0) (hh : (B*A) h h≠0) (hne : g≠h) :
    Option ↥C.S↪J := by
  refine ⟨C.splitLift A B g h,?_⟩
  intro i j he
  cases i with
  | none=>
    cases j with
    | none=>rfl
    | some e=>
      change h=C.lift A B g e at he
      cases hv : e.val with
      | none=>exact False.elim (hne (by simpa [lift,collapsedLabel,hv] using he.symm))
      | some d=>
        have hhd : h=d.val := by simpa [lift,collapsedLabel,hv] using he
        exact False.elim (hh (hhd.symm ▸ d.property.1))
  | some i=>
    cases j with
    | none=>
      change C.lift A B g i=h at he
      cases hv : i.val with
      | none=>exact False.elim (hne (by simpa [lift,collapsedLabel,hv] using he))
      | some d=>
        have hhd : d.val=h := by simpa [lift,collapsedLabel,hv] using he
        exact False.elim (hh (hhd ▸ d.property.1))
    | some j=>
      exact congrArg some ((C.liftEmb A B hg).injective he)

theorem splitLift_active {g h : J} (hg : (B*A) g g≠0) (hh : (B*A) h h≠0)
    (i : Option ↥C.S) : IsActive A B (C.splitLift A B g h i) := by
  cases i with
  | none=>exact nonzero_trace_isActive A B hh
  | some i=>exact C.lift_active A B hg i

/-- If no single traced label realizes both incident edges of the
collapsed N vertex, use two actual traced labels. The selected outgoing
one cannot have the incoming O edge, and the selected incoming one
cannot have the outgoing O edge. The remaining trace-to-trace entry
is nonzero by the actual pair property. The determinant then has the
unique split-permutation term. -/
theorem split_trace_det (c : ↥C.S) (hc : c.val=none)
    {t s : OLabels A B} (ht : (C.σ.symm c).val=some t) (hs : (C.σ c).val=some s)
    {g h : J} (hg : (B*A) g g≠0) (hh : (B*A) h h≠0)
    (hOut : (B*A) g s.val≠0) (hIn : (B*A) t.val h≠0)
    (hNN : pairTerm (B*A) g h=0)
    (hNoCommon : ¬∃ n : J,(B*A) n n≠0∧(B*A) n s.val≠0∧(B*A) t.val n≠0) :
    ∃ f : Option ↥C.S↪J, (∀ i,IsActive A B (f i)) ∧ ((B*A).submatrix f f).det≠0 := by
  classical
  have hne : g≠h := by
    intro he
    exact hNoCommon ⟨g,hg,hOut,he.symm ▸ hIn⟩
  let f := C.splitLiftEmb A B hg hh hne
  let M := (B*A).submatrix f f
  let σ := splitPerm C.σ c
  have none_iff (i : ↥C.S) : i.val=none ↔ i=c :=
    ⟨fun he=>Subtype.ext (he.trans hc.symm),fun he=>he.symm ▸ hc⟩
  have hsne := C.sigma_ne A B c
  have htne : C.σ.symm c≠c := by
    intro he
    exact hsne (by simpa using congrArg C.σ he.symm)
  have hMnone : M none (some c)≠0 := by
    change (B*A) h (C.lift A B g c)≠0
    simpa [lift,collapsedLabel,hc] using (cross_nonzero_of_traced_pair hg hh hNN).2
  have hMain (i : Option ↥C.S) : M i (σ i)≠0 := by
    cases i with
    | none=>exact hMnone
    | some i=>
      by_cases hi : C.σ i=c
      · have he : i=C.σ.symm c := C.σ.apply_eq_iff_eq_symm_apply.mp hi
        have hh' : σ (some i)=none := by simp [σ,hi]
        rw [hh']
        change (B*A) (C.lift A B g i) h≠0
        rw [he]
        simpa [lift,collapsedLabel,ht] using hIn
      · have hh' : σ (some i)=some (C.σ i) := by simp [σ,hi]
        rw [hh']
        change (B*A) (C.lift A B g i) (C.lift A B g (C.σ i))≠0
        by_cases hci : i=c
        · subst i
          simpa [lift,collapsedLabel,hc,hs] using hOut
        · exact collapsedLabel_O_edge A B (fun he=>hci ((none_iff i).mp he))
            (fun he=>hi ((none_iff (C.σ i)).mp he)) ((C.edge_iff i (C.σ i)).mpr rfl)
  have hAllow (i j : Option ↥C.S) (hij : M i j≠0) :
      σ i=j ∨ ((i=some c∨i=none)∧(j=some c∨j=none)) := by
    cases i with
    | none=>
      cases j with
      | none=>exact Or.inr ⟨Or.inr rfl,Or.inr rfl⟩
      | some j=>
        by_cases hj : j=c
        · exact Or.inl (congrArg some hj.symm)
        · have hjO : j.val≠none := fun he=>hj ((none_iff j).mp he)
          change (B*A) h (C.lift A B g j)≠0 at hij
          rw [C.lift_O_independent A B g h j hjO] at hij
          have he : (B*A) (C.lift A B h c) (C.lift A B h j)≠0 := by
            simpa [lift,collapsedLabel,hc] using hij
          have hEdge : collapsedEdge A B c.val j.val := collapsedLabel_edge A B hh (Or.inr hjO) he
          have hsj : C.σ c=j := (C.edge_iff c j).mp hEdge
          rw [←hsj] at hij
          have hhs : (B*A) h s.val≠0 := by simpa [lift,collapsedLabel,hs] using hij
          exact False.elim (hNoCommon ⟨h,hh,hhs,hIn⟩)
    | some i=>
      cases j with
      | none=>
        by_cases hi : i=c
        · exact Or.inr ⟨Or.inl (congrArg some hi),Or.inr rfl⟩
        · have hiO : i.val≠none := fun he=>hi ((none_iff i).mp he)
          change (B*A) (C.lift A B g i) h≠0 at hij
          rw [C.lift_O_independent A B g h i hiO] at hij
          have he : (B*A) (C.lift A B h i) (C.lift A B h c)≠0 := by
            simpa [lift,collapsedLabel,hc] using hij
          have hEdge := collapsedLabel_edge A B hh (Or.inl hiO) he
          have he' := (C.edge_iff i c).mp hEdge
          exact Or.inl (by simp [σ,he'])
      | some j=>
        by_cases hj : j=c
        · by_cases hi : i=c
          · exact Or.inr ⟨Or.inl (congrArg some hi),Or.inl (congrArg some hj)⟩
          · have hiO : i.val≠none := fun he=>hi ((none_iff i).mp he)
            subst j
            change (B*A) (C.lift A B g i) (C.lift A B g c)≠0 at hij
            have he := (C.edge_iff i c).mp (collapsedLabel_edge A B hg (Or.inl hiO) hij)
            have hit := C.σ.apply_eq_iff_eq_symm_apply.mp he
            rw [hit] at hij
            have htg : (B*A) t.val g≠0 := by simpa [lift,collapsedLabel,hc,ht] using hij
            exact False.elim (hNoCommon ⟨g,hg,hOut,htg⟩)
        · have hjO : j.val≠none := fun he=>hj ((none_iff j).mp he)
          change (B*A) (C.lift A B g i) (C.lift A B g j)≠0 at hij
          have he := (C.edge_iff i j).mp (collapsedLabel_edge A B hg (Or.inr hjO) hij)
          exact Or.inl (by simp [σ,he,hj])
  have hDet : M.det≠0 := by
    apply det_perm_with_two_extra M σ (some c) none (by simp)
    · rfl
    · simp [σ,hsne]
    · simp [σ,hsne]
    · simp [σ,htne]
    · simp [σ]
    · exact hMain
    · exact hAllow
  exact ⟨f,C.splitLift_active A B hg hh,hDet⟩

end PermSupport

/-- The complete global O-free consequence of the active principal
layers, using the verified four-way source/sink theorem and actual
finite principal determinants. -/
theorem minimum_no_O_of_active_layers [CharP K 3] (hMin : MinimumFailure A B)
    (hNotSink : ∀ d : J, (B*A) d d=0 → (∃ i : Fin 4,A i d*B d i≠0) →
      ¬(∀ e : J,(∃ i : Fin 4,A i e*B e i≠0)→(B*A) d e=0))
    (hNotSource : ∀ d : J, (B*A) d d=0 → (∃ i : Fin 4,A i d*B d i≠0) →
      ¬(∀ e : J,(∃ i : Fin 4,A i e*B e i≠0)→(B*A) e d=0))
    (hTriple : ∀ g h p,IsActive A B g→IsActive A B h→IsActive A B p→tripleTerm (B*A) g h p=0)
    (hFour : ∀ (f : Fin 4↪J),(∀ i,IsActive A B (f i))→((B*A).submatrix f f).det=0) :
    ∀ g,IsActive A B g→(B*A) g g≠0 := by
  classical
  intro g hg ht
  have hZero := minimum_active_principals_zero A B hMin hTriple hFour
  obtain ⟨C⟩ := collapsed_permSupport_exists A B hMin hNotSink hNotSource ⟨⟨g,ht,hg⟩⟩
  have hc2 := C.card_two (collapsed_loopless A B)
  obtain ⟨n,hn⟩ := exists_traced A B hMin
  by_cases hC : none∈C.S
  · let c : ↥C.S := ⟨none,hC⟩
    obtain ⟨t,s,ht,hs⟩ := C.exists_neighbor_labels A B c rfl
    by_cases hCommon : ∃ n : J,(B*A) n n≠0∧(B*A) n s.val≠0∧(B*A) t.val n≠0
    · obtain ⟨n,hn,hOut,hIn⟩ := hCommon
      have hDet := C.common_trace_det A B c rfl ht hs hn hOut hIn
      exact hDet (injected_principal_zero (B*A) (activeSet A B) hZero
        (C.liftEmb A B hn) (fun i=>(mem_activeSet A B _).mpr (C.lift_active A B hn i)) (by simpa using hc2))
    · have hOut := (C.edge_iff c (C.σ c)).mpr rfl
      have hIn := (C.edge_iff (C.σ.symm c) c).mpr (C.σ.apply_symm_apply c)
      change collapsedEdge A B none (C.σ c).val at hOut
      change collapsedEdge A B (C.σ.symm c).val none at hIn
      rw [hs] at hOut
      rw [ht] at hIn
      obtain ⟨u,hu,huOut⟩ : ∃ u : J,(B*A) u u≠0∧(B*A) u s.val≠0 := hOut
      obtain ⟨v,hv,hvIn⟩ : ∃ v : J,(B*A) v v≠0∧(B*A) t.val v≠0 := hIn
      obtain ⟨f,hf,hDet⟩ := C.split_trace_det A B c rfl ht hs hu hv huOut hvIn
        (minimum_trace_pair_zero A B hMin u v hu hv) hCommon
      exact hDet (injected_principal_zero (B*A) (activeSet A B) hZero f
        (fun i=>(mem_activeSet A B _).mpr (hf i)) (by rw [Fintype.card_option,Fintype.card_coe]; omega))
  · have hDet := C.O_only_det A B hn hC
    exact hDet (injected_principal_zero (B*A) (activeSet A B) hZero
      (C.liftEmb A B hn) (fun i=>(mem_activeSet A B _).mpr (C.lift_active A B hn i)) (by simpa using hc2))

#print axioms minimum_no_O_of_active_layers

end
end SerialFour
