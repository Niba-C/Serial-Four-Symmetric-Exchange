import ExactExchange.WitnessNormalize

open scoped BigOperators Matrix

namespace MatroidGap
namespace WitnessChart

variable {I F G K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G]
  {A : Matrix I (F ⊕ G) K} {B : Matrix (F ⊕ G) I K}

/-- Real donor labels and artificial original coordinate axes are disjoint. -/
abbrev Aug (c : WitnessChart A B) := (F ⊕ G) ⊕ c.W

noncomputable section

def goodDecode (c : WitnessChart A B) : c.R ⊕ c.N ≃ G :=
  Equiv.sumCompl (fun g => g ∈ c.Gs)

@[simp] theorem goodDecode_inl (c : WitnessChart A B) (g : c.R) :
    c.goodDecode (Sum.inl g) = g.val := rfl

@[simp] theorem goodDecode_inr (c : WitnessChart A B) (g : c.N) :
    c.goodDecode (Sum.inr g) = g.val := rfl

def decodeLabel (c : WitnessChart A B) :
    ((c.R ⊕ c.N) ⊕ c.E) → c.Aug
  | Sum.inl g => Sum.inl (Sum.inr (c.goodDecode g))
  | Sum.inr (Sum.inl w) => Sum.inr w
  | Sum.inr (Sum.inr f) => Sum.inl (Sum.inl f.val)

theorem decodeLabel_injective (c : WitnessChart A B) :
    Function.Injective c.decodeLabel := by
  intro x y h
  rcases x with x | (x|x) <;> rcases y with y | (y|y) <;>
    simp [decodeLabel] at h ⊢
  · exact h
  · exact h
  · exact Subtype.ext h

theorem decode_ne_fixed (c : WitnessChart A B) (x : (c.R ⊕ c.N) ⊕ c.E)
    (f : ↥c.Fs) : c.decodeLabel x ≠ Sum.inl (Sum.inl f.val) := by
  rcases x with g | (w|g)
  · simp [decodeLabel]
  · simp [decodeLabel]
  · intro h
    have hg : g.val = f.val := by simpa [decodeLabel] using h
    exact g.property (hg ▸ f.property)

def liftDonors (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) : c.W ↪ c.Aug :=
  ⟨Sum.elim (fun x : ↥c.Fs => Sum.inl (Sum.inl x.val))
      (fun r => c.decodeLabel (f r)), by
    intro x y h
    cases x with
    | inl x =>
        cases y with
        | inl y =>
          have hxy : x.val = y.val := by simpa using h
          exact congrArg Sum.inl (Subtype.ext hxy)
        | inr y => exact False.elim (c.decode_ne_fixed (f y) x h.symm)
    | inr x =>
        cases y with
        | inl y => exact False.elim (c.decode_ne_fixed (f x) y h)
        | inr y => exact congrArg Sum.inr (f.injective (c.decodeLabel_injective h))⟩

@[simp] theorem liftDonors_inl (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (x : ↥c.Fs) :
    c.liftDonors f (Sum.inl x) = Sum.inl (Sum.inl x.val) := rfl

@[simp] theorem liftDonors_inr (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (x : c.R) :
    c.liftDonors f (Sum.inr x) = c.decodeLabel (f x) := rfl

theorem lift_external (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (r : c.R) (e : c.E)
    (he : f r = Sum.inr e) :
    c.liftDonors f (Sum.inr r) = c.decodeLabel (Sum.inr e) := by
  rw [liftDonors_inr,he]

theorem lift_good_other (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (r0 : c.R)
    (h : ∀ r, r ≠ r0 → ∃ g : c.R ⊕ c.N, f r = Sum.inl g)
    (r : {r : c.R // r ≠ r0}) :
    ∃ g : G, c.liftDonors f (Sum.inr r.val) = Sum.inl (Sum.inr g) := by
  obtain ⟨g,hg⟩ := h r.val r.property
  exact ⟨c.goodDecode g, by rw [liftDonors_inr,hg]; rfl⟩

/-- All good labels of a one-external augmented basis, each counted once. -/
def goodSet (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (r0 : c.R)
    (h : ∀ r, r ≠ r0 → ∃ g : c.R ⊕ c.N, f r = Sum.inl g) : Finset G :=
  Finset.univ.map ⟨fun r : {r : c.R // r ≠ r0} =>
    Classical.choose (c.lift_good_other f r0 h r), by
      intro r s hrs
      apply Subtype.ext
      have hr := Classical.choose_spec (c.lift_good_other f r0 h r)
      have hs := Classical.choose_spec (c.lift_good_other f r0 h s)
      change Classical.choose (c.lift_good_other f r0 h r) =
        Classical.choose (c.lift_good_other f r0 h s) at hrs
      rw [hrs] at hr
      exact Sum.inr.inj ((c.liftDonors f).injective (hr.trans hs.symm))⟩

theorem goodSet_card (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (r0 : c.R)
    (h : ∀ r, r ≠ r0 → ∃ g : c.R ⊕ c.N, f r = Sum.inl g) :
    (c.goodSet f r0 h).card = c.Gs.card - 1 := by
  classical
  unfold goodSet
  rw [Finset.card_map,Finset.card_univ]
  rw [Fintype.card_subtype_compl]
  simp

theorem mem_goodSet (c : WitnessChart A B)
    (f : c.R ↪ ((c.R ⊕ c.N) ⊕ c.E)) (r0 : c.R)
    (e : c.E) (he : f r0 = Sum.inr e)
    (h : ∀ r, r ≠ r0 → ∃ g : c.R ⊕ c.N, f r = Sum.inl g) (g : G) :
    g ∈ c.goodSet f r0 h ↔
      ∃ w : c.W, c.liftDonors f w = Sum.inl (Sum.inr g) := by
  classical
  constructor
  · intro hg
    obtain ⟨r,_,hr⟩ := Finset.mem_map.mp hg
    exact ⟨Sum.inr r.val, by
      have hp := Classical.choose_spec (c.lift_good_other f r0 h r)
      change Classical.choose (c.lift_good_other f r0 h r) = g at hr
      exact hp.trans (congrArg (fun a : G => (Sum.inl (Sum.inr a) : c.Aug)) hr)⟩
  · rintro ⟨w,hw⟩
    cases w with
    | inl x => simp at hw
    | inr r =>
      have hr : r ≠ r0 := by
        intro hr
        subst r
        rw [c.lift_external f r0 e he] at hw
        cases e <;> simp [decodeLabel] at hw
      let x : {r : c.R // r ≠ r0} := ⟨r,hr⟩
      apply Finset.mem_map.mpr
      refine ⟨x,Finset.mem_univ _,?_⟩
      have hx := Classical.choose_spec (c.lift_good_other f r0 h x)
      change c.liftDonors f (Sum.inr r) =
        Sum.inl (Sum.inr (Classical.choose (c.lift_good_other f r0 h x))) at hx
      have hh := hx.symm.trans hw
      exact Sum.inr.inj (Sum.inl.inj hh)

end
end WitnessChart

#print axioms WitnessChart.liftDonors
#print axioms WitnessChart.goodSet_card
#print axioms WitnessChart.mem_goodSet

end MatroidGap
