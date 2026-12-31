import SerialFour.OSourceSink
import SerialFour.Source32Main
import SerialFour.CharThreeSource23Actual
import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33Main
import SerialFour.OMissingFinish
import SerialFour.DenseO2Finish

open Matrix
namespace SerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- All FOUR ordered support cases for an O source. No transposition
mistake is possible: the A2/B3 source uses the repaired V4 theorem,
A3/B2 uses its separate proof, and A3/B3 uses the full TypeS/TypeK proof. -/
theorem minimum_O_not_source [CharP K 3] (hMin : MinimumFailure A B)
    (g : J) (ht : (B*A) g g=0) (ha : ∃ i,A i g*B g i≠0)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) : False := by
  obtain ⟨r,s,hrs,hr,hs,hOnly⟩ := minimum_O_two_active A B hMin g ht ha
  obtain ⟨k,l,hrk,hrl,hsk,hsl,hkl⟩ := PairData.exists_complement_pair r s hrs
  have hrows := four_exhaust hrs hrk.symm hsk.symm hrl.symm hsl.symm hkl
  obtain ⟨hrA,hrB⟩ := mul_ne_zero_iff.mp hr
  obtain ⟨hsA,hsB⟩ := mul_ne_zero_iff.mp hs
  have hkI : A k g*B g k=0 := by by_contra hn; exact (hOnly k hn).elim hrk.symm hsk.symm
  have hlI : A l g*B g l=0 := by by_contra hn; exact (hOnly l hn).elim hrl.symm hsl.symm
  obtain ⟨⟨a,ha0⟩,⟨b,hb0⟩⟩ := minimum_O_no_dense A B hMin g ht ha
  have hMissingA : A k g=0∨A l g=0 := by
    rcases hrows a with hh|hh|hh|hh
    · exact False.elim (hrA (hh ▸ ha0))
    · exact False.elim (hsA (hh ▸ ha0))
    · exact Or.inl (hh ▸ ha0)
    · exact Or.inr (hh ▸ ha0)
  have hMissingB : B g k=0∨B g l=0 := by
    rcases hrows b with hh|hh|hh|hh
    · exact False.elim (hrB (hh ▸ hb0))
    · exact False.elim (hsB (hh ▸ hb0))
    · exact Or.inl (hh ▸ hb0)
    · exact Or.inr (hh ▸ hb0)
  have hSparse : Source32.ONoDense A B := fun d ht hd=>minimum_O_no_dense A B hMin d ht hd
  by_cases hkA : A k g=0
  · by_cases hlA : A l g=0
    · by_cases hkB : B g k=0
      · by_cases hlB : B g l=0
        · apply minimum_O22_not_source A B hMin g r s hrs hr hs
          · intro i hi hj
            rcases hrows i with hh|hh|hh|hh
            · exact False.elim (hi hh)
            · exact False.elim (hj hh)
            · exact hh.symm ▸ hkA
            · exact hh.symm ▸ hlA
          · intro i hi hj
            rcases hrows i with hh|hh|hh|hh
            · exact False.elim (hi hh)
            · exact False.elim (hj hh)
            · exact hh.symm ▸ hkB
            · exact hh.symm ▸ hlB
          · exact ht
          · exact hSource
        · exact Source23.minimum_O23_not_source A B hMin g r s l k hrs hrl hrk hsl hsk hkl.symm
            hrA hsA hlA hkA hrB hsB hlB hkB ht hSource
      · have hlB := hMissingB.resolve_left hkB
        exact Source23.minimum_O23_not_source A B hMin g r s k l hrs hrk hrl hsk hsl hkl
          hrA hsA hkA hlA hrB hsB hkB hlB ht hSource
    · have hlB := (mul_eq_zero.mp hlI).resolve_left hlA
      by_cases hkB : B g k=0
      · exact Source32.minimum_O32_not_source A B hMin hSparse g r s l k hrs hrl hrk hsl hsk hkl.symm
          hrA hsA hlA hkA hrB hsB hlB hkB ht hSource
      · exact Source33.minimum_O33_not_source A B hMin g r s l k hrs hrl hrk hsl hsk hkl.symm
          hrA hsA hlA hkA hrB hsB hlB hkB ht hSource
  · have hlA := hMissingA.resolve_left hkA
    have hkB := (mul_eq_zero.mp hkI).resolve_left hkA
    by_cases hlB : B g l=0
    · exact Source32.minimum_O32_not_source A B hMin hSparse g r s k l hrs hrk hrl hsk hsl hkl
        hrA hsA hkA hlA hrB hsB hkB hlB ht hSource
    · exact Source33.minimum_O33_not_source A B hMin g r s k l hrs hrk hrl hsk hsl hkl
        hrA hsA hkA hlA hrB hsB hkB hlB ht hSource

/-- The sink assertion is now a legitimate transpose of the complete
source table (and not a replacement for its opposite orientation). -/
theorem minimum_O_not_sink [CharP K 3] (hMin : MinimumFailure A B)
    (g : J) (ht : (B*A) g g=0) (ha : ∃ i,A i g*B g i≠0)
    (hSink : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) g d=0) : False := by
  apply minimum_O_not_source B.transpose A.transpose (minimum_transpose A B hMin) g
  · rw [←Matrix.transpose_mul]
    exact ht
  · simpa [mul_comm] using ha
  · intro d hd
    rw [←Matrix.transpose_mul]
    exact hSink d (by simpa [mul_comm] using hd)

#print axioms minimum_O_not_source
#print axioms minimum_O_not_sink

end SerialFour
