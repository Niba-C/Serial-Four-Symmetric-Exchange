import SerialFour.Source32Coordinates
import SerialFour.CharThreeActualClassificationFinal

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- A genuine L trace survives in every characteristic (the mass is 1). -/
theorem L_traced_exists {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1) (hPair : ∀ d, pairTerm (B*A) g d=0)
    (hProp : SourceProperties A B) :
    ∃ a : J, IsL A a ∧ (B*A) a a≠0 := by
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J,y A a*Y B a≠0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _=>hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  exact ⟨a,haL,by rwa [L_mass A B h hPair hProp a haL]⟩

/-- Even when the neutral trace mass is zero, a nonzero L regular row
exists: otherwise a traced L donor has no mixed principal pair partner. -/
theorem exists_L_regular_row_charThree [CharP K 3] {g : J} {γ : K}
    (h : Shape A B g γ) (hAB : A*B=1)
    (hPair : ∀ e,pairTerm (B*A) g e=0)
    (hNN : ∀ d e,(B*A) d d≠0→(B*A) e e≠0→pairTerm (B*A) d e=0)
    (hPartner : ActualPartnerGate A B) :
    ∃ a : J,IsL A a ∧ (W B a≠0∨Z B a≠0) := by
  classical
  by_contra hn
  push_neg at hn
  have htL (d : J) (hd : IsL A d) : (B*A) d d=y A d*Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hd
    obtain ⟨hW,hZ⟩ := hn d hd
    rw [adapted_gram A B,hX,hW,hZ]
    ring
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J,y A a * Y B a≠0 := by
    by_contra hn'
    push_neg at hn'
    rw [Finset.sum_eq_zero (fun d _=>hn' d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a≠0 := by rwa [htL a haL]
  obtain ⟨d,hT⟩ := hPartner a haN
  obtain ⟨haW,haZ⟩ := hn a haL
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  have had : (B*A) a d=Y B a*y A d := by
    rw [adapted_gram A B,haX,haW,haZ]
    ring
  by_cases hdL : IsL A d
  · obtain ⟨hdW,hdZ⟩ := hn d hdL
    have hdX := (L_R_disjoint A B h hPair d).resolve_left hdL
    have hda : (B*A) d a=Y B d*y A a := by
      rw [adapted_gram A B,hdX,hdW,hdZ]
      ring
    apply hT
    unfold pairTerm
    rw [htL a haL,htL d hdL,had,hda]
    ring
  · have hy : y A d=0 := by simpa [IsL] using hdL
    by_cases hdN : (B*A) d d=0
    · apply hT
      unfold pairTerm
      rw [had,hy,hdN]
      ring
    · exact hT (hNN a d haN hdN)

#print axioms SerialFour.Source32.L_traced_exists
#print axioms SerialFour.Source32.exists_L_regular_row_charThree
end SerialFour.Source32
