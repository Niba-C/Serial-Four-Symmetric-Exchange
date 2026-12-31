import SafeSerialFour.PrincipalCycle

namespace SafeSerialFour
noncomputable section
variable {α : Type} [DecidableEq α]

def OutClosed (R : α→α→Prop) (S : Finset α) : Prop :=
  S.Nonempty ∧ ∀ x∈S,∃ y∈S,R x y

/-- A nonempty finite induced subrelation whose entire edge support is a
permutation. Its cardinality is at least two if the relation is loopless. -/
structure PermSupport (R : α→α→Prop) where
  S : Finset α
  nonempty : S.Nonempty
  σ : Equiv.Perm ↥S
  edge_iff : ∀ i j : ↥S,R i.val j.val ↔ σ i=j

theorem PermSupport.card_two {R : α→α→Prop} (C : PermSupport R)
    (hLoop : ∀ x,¬R x x) : 2≤C.S.card := by
  obtain ⟨x,hx⟩ := C.nonempty
  have hp := (C.edge_iff ⟨x,hx⟩ (C.σ ⟨x,hx⟩)).mpr rfl
  have hneq : x≠(C.σ ⟨x,hx⟩).val := by
    intro he
    apply hLoop x
    simpa only [←he] using hp
  have hsub : {x,(C.σ ⟨x,hx⟩).val} ⊆ C.S := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h|h
    · exact h.symm ▸ hx
    · exact (Finset.mem_singleton.mp h).symm ▸ (C.σ ⟨x,hx⟩).property
  have hh := Finset.card_le_card hsub
  simpa [hneq] using hh

/-- A minimum nonempty outgoing-closed induced subrelation has unique
outgoing edges: every choice of a successor on it must be a bijection
(otherwise its proper image is a smaller outgoing-closed set).
Changing one successor to an alternative neighbor would destroy
injectivity. This is a finite shortest-cycle substitute that does not
require a walk-length construction. -/
theorem permSupport_of_outClosed (R : α→α→Prop)
    (h : ∃ S : Finset α,OutClosed R S) : Nonempty (PermSupport R) := by
  classical
  have hNat : ∃ n : ℕ,∃ S : Finset α, OutClosed R S ∧ S.card=n := by
    obtain ⟨S,hS⟩ := h
    exact ⟨S.card,S,hS,rfl⟩
  obtain ⟨S,hS,hCard⟩ := Nat.find_spec hNat
  have hMin (T : Finset α) (hT : OutClosed R T) : S.card≤T.card := by
    rw [hCard]
    exact Nat.find_min' hNat ⟨T,hT,rfl⟩
  have all_surj (f : ↥S→↥S) (hf : ∀ i,R i.val (f i).val) : Function.Surjective f := by
    by_contra hn
    unfold Function.Surjective at hn
    push_neg at hn
    obtain ⟨x,hx⟩ := hn
    let T := Finset.univ.image (fun i : ↥S=>(f i).val)
    have hsub : T⊆S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact (f i).property
    have hxN : x.val∉T := by
      intro he
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      exact hx i (Subtype.ext hi)
    have hlt : T⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he=>hxN (he.symm ▸ x.property)⟩
    have hT : OutClosed R T := by
      constructor
      · obtain ⟨i,hi⟩ := hS.1
        exact ⟨(f ⟨i,hi⟩).val,Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩⟩
      · intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨(f (f i)).val,Finset.mem_image.mpr ⟨f i,Finset.mem_univ _,rfl⟩,hf (f i)⟩
    exact (not_lt_of_ge (hMin T hT)) (Finset.card_lt_card hlt)
  have all_inj (f : ↥S→↥S) (hf : ∀ i,R i.val (f i).val) : Function.Injective f :=
    Finite.injective_iff_surjective.mpr (all_surj f hf)
  have hfexists : ∀ i : ↥S,∃ j : ↥S,R i.val j.val := by
    intro i
    obtain ⟨j,hj,he⟩ := hS.2 i.val i.property
    exact ⟨⟨j,hj⟩,he⟩
  choose f hf using hfexists
  let σ : Equiv.Perm ↥S := Equiv.ofBijective f ⟨all_inj f hf,all_surj f hf⟩
  have hunique (i j : ↥S) (hij : R i.val j.val) : f i=j := by
    by_contra hn
    obtain ⟨k,hk⟩ := all_surj f hf j
    have hki : k≠i := fun he=>hn (he ▸ hk)
    let f' := Function.update f i j
    have hf' (a : ↥S) : R a.val (f' a).val := by
      by_cases ha : a=i
      · subst a
        simpa [f'] using hij
      · simpa [f',Function.update_of_ne ha] using hf a
    have he : f' i=f' k := by simp [f',Function.update_of_ne hki,hk]
    exact hki ((all_inj f' hf' he).symm)
  exact ⟨⟨S,hS.1,σ,fun i j=>⟨hunique i j,fun h=>h ▸ hf i⟩⟩⟩

/-- Incoming-closed relation gives the same permutation support after
inverting the successor permutation of the reverse relation. -/
theorem permSupport_of_inClosed (R : α→α→Prop)
    (h : ∃ S : Finset α, S.Nonempty ∧ ∀ x∈S,∃ y∈S,R y x) :
    Nonempty (PermSupport R) := by
  obtain ⟨C⟩ := permSupport_of_outClosed (fun x y=>R y x) h
  refine ⟨⟨C.S,C.nonempty,C.σ.symm,fun i j=>?_⟩⟩
  rw [C.edge_iff j i]
  exact ⟨fun he=>C.σ.symm_apply_eq.mpr he.symm,
    fun he=>(C.σ.symm_apply_eq.mp he).symm⟩

#print axioms permSupport_of_outClosed
#print axioms permSupport_of_inClosed
end
end SafeSerialFour
