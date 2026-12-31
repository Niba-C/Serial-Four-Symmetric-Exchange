import SafeSerialFour.SafeCharFour
import SafeSerialFour.MinimalAtoms

namespace SafeSerialFour

/-- Package an actual failed rank-four rectangular identity frame, with its
own finite donor type. This permits a genuine natural-number minimum
argument over smaller finite label sets. -/
structure FailureFrame (K : Type) [Field K] where
  donors : Type
  donorFinite : Fintype donors
  donorDecEq : DecidableEq donors
  A : Matrix (Fin 4) donors K
  B : Matrix donors (Fin 4) K
  identity_prod : letI := donorFinite; A * B = 1
  failure : letI := donorFinite; letI := donorDecEq; ¬ Serial4 A B

namespace FailureFrame

variable {K : Type} [Field K]

def size (F : FailureFrame K) : ℕ :=
  @Fintype.card F.donors F.donorFinite

def IsMinimum (F : FailureFrame K) : Prop :=
  letI := F.donorFinite
  letI := F.donorDecEq
  MinimumFailure F.A F.B

/-- Every actual failure over a fixed field has a minimum-size failure
over that same field. The minimum is over the actual finite donor count,
not a rank or a chosen normalization. -/
theorem exists_minimum (F : FailureFrame K) :
    ∃ G : FailureFrame K, G.IsMinimum := by
  classical
  let p : ℕ → Prop := fun n => ∃ G : FailureFrame K, G.size = n
  have hex : ∃ n, p n := ⟨F.size,F,rfl⟩
  obtain ⟨G,hG⟩ := Nat.find_spec hex
  refine ⟨G,?_⟩
  letI := G.donorFinite
  letI := G.donorDecEq
  change MinimumFailure G.A G.B
  refine ⟨G.identity_prod,G.failure,?_⟩
  intro L instF instD hl C D hCD
  by_contra hn
  let H : FailureFrame K := ⟨L,instF,instD,C,D,hCD,hn⟩
  have hmin := Nat.find_min' hex (show p H.size from ⟨H,rfl⟩)
  change H.size < G.size at hl
  rw [hG] at hl
  omega

end FailureFrame

/-- Explicit global reduction: excluding minimum-size actual identity-frame
failures over every characteristic-zero field would prove the precise
rectangular theorem. The difficult exclusion is deliberately an explicit
hypothesis; this theorem makes no claim to have discharged it. -/
theorem rectangular_of_no_minima
    (h : ∀ (K : Type) [Field K] [SafeCharFour K]
        (F : FailureFrame K), ¬ F.IsMinimum) :
    RectangularConjecture := by
  intro J K instJ instDJ instK instC A B hAB
  by_contra hn
  let F : FailureFrame K := ⟨J,instJ,instDJ,A,B,hAB,hn⟩
  obtain ⟨G,hG⟩ := F.exists_minimum
  exact h K G hG

#print axioms FailureFrame.exists_minimum
#print axioms rectangular_of_no_minima

end SafeSerialFour
