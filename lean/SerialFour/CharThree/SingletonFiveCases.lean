import SerialFour.CharThree.SingletonPartnerTypes
import SerialFour.CharThree.Cert1200
import SerialFour.CharThree.Cert1001
import SerialFour.CharThree.Cert1002
import SerialFour.CharThree.Cert1230
import SerialFour.CharThree.FinalUnique
import SerialFour.SingletonCycleTypes

open Matrix
open scoped BigOperators
namespace SerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem contradiction_of_four_c3 
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (d0 d1 d2 d3 : J) {a b c d : AtomRep K}
    (h0 : HasRep A B d0 a) (h1 : HasRep A B d1 b)
    (h2 : HasRep A B d2 c) (h3 : HasRep A B d3 d)
    (cert : SerialFlag (normA ![a,b,c,d]) (normB ![a,b,c,d])) : False := by
  apply hMin.2.1
  apply (serialFlag_iff_serial4 A B).mp
  apply normalized_serial_lift A B ![a,b,c,d] ![d0,d1,d2,d3] _ cert
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3


theorem singleton1200_impossible_c3 
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1200 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d0,T0⟩ := C.exists_type_c3 F 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d3,T3⟩ := C.exists_type_c3 F 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1200_0 A B x y d0).mp T0 with a0|c0
  · rcases (types1200_3 A B x y d3).mp T3 with a3|c3
    · obtain ⟨d1,T1⟩ := C.exists_type_c3 F 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases (types1200_1 A B x y d1).mp T1 with a1|b1|c1
      · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d0 d1 (C.rep 0) (C.rep 3) a0 a1
          (cert1200_4_c3 x y hx hy hx1 hy1 hxy)
      · obtain ⟨d2,T2⟩ := C.exists_type_c3 F 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases (types1200_2 A B x y d2).mp T2 with a2|b2|c2
        · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d0 d2 (C.rep 0) (C.rep 3) a0 a2
            (cert1200_7_c3 x y hx hy hx1 hy1 hxy)
        · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d0 d2 (C.rep 0) (C.rep 3) a0 b2
            (cert1200_8_c3 x y hx hy hx1 hy1 hxy)
        · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d0 d2 (C.rep 0) (C.rep 1) a0 c2
            (cert1200_6_c3 x y hx hy hx1 hy1 hxy)
      · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d0 d1 (C.rep 0) (C.rep 1) a0 c1
          (cert1200_5_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d0 d3 (C.rep 0) (C.rep 1) a0 c3
        (cert1200_1_c3 x y hx hy hx1 hy1 hxy)
  · rcases (types1200_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d0 d3 (C.rep 0) (C.rep 1) c0 a3
        (cert1200_2_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d0 d3 (C.rep 0) (C.rep 3) c0 c3
        (cert1200_3_c3 x y hx hy hx1 hy1 hxy)

theorem singleton1001_impossible_c3 
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1001 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d1,T1⟩ := C.exists_type_c3 F 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1001_1 A B x y d1).mp T1 with c12|c13
  · obtain ⟨d3,T3⟩ := C.exists_type_c3 F 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d1 d3 (C.rep 0) (C.rep 2) c12
      ((types1001_3 A B x y d3).mp T3) (cert1001_1_c3 x y hx hy hx1 hy1 hxy)
  · obtain ⟨d0,T0⟩ := C.exists_type_c3 F 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1001_0 A B x y d0).mp T0 with c02|c03
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d1 (C.rep 0) (C.rep 2) c02 c13
        (cert1001_3_c3 x y hx hy hx1 hy1 hxy)
    · obtain ⟨d2,T2⟩ := C.exists_type_c3 F 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d2 (C.rep 0) (C.rep 2) c03
        ((types1001_2 A B x y d2).mp T2) (cert1001_2_c3 x y hx hy hx1 hy1 hxy)

theorem singleton1002_impossible_c3 
    (hTwo : (2:K)≠0) (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1002 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d0,T0⟩ := C.exists_type_c3 F 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d3,T3⟩ := C.exists_type_c3 F 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1002_0 A B x y d0).mp T0 with a0|c02|c03
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) a0 a3
        (cert1002_8_c3 x y hTwo hx hy hx1 hy1 hxy)
    · obtain ⟨d1,T1⟩ := C.exists_type_c3 F 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases (types1002_1 A B x y d1).mp T1 with c12|c13
      · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d1 d0 (C.rep 0) (C.rep 3) c12 a0
          (cert1002_9_c3 x y hTwo hx hy hx1 hy1 hxy)
      · exact contradiction_of_four_c3 A B hMin (n 0) (n 3) d1 d0 (C.rep 0) (C.rep 3) c13 a0
          (cert1002_10_c3 x y hTwo hx hy hx1 hy1 hxy)
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c02 a3
        (cert1002_6_c3 x y hTwo hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c02 c3
        (cert1002_7_c3 x y hTwo hx hy hx1 hy1 hxy)
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c03 a3
        (cert1002_4_c3 x y hTwo hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c03 c3
        (cert1002_5_c3 x y hTwo hx hy hx1 hy1 hxy)


theorem cycle_onlyB_zero_c3 
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1230 n) (d : J)
    (mixed : pairTerm (B*A) (n 0) d≠0) : HasRep A B d (cycleB 0) := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  have T := C.partner_types_c3 F 0 2 3 d (by decide) (by decide) (by decide) (by decide) (by decide)
    (C.partner_inactive_c3 F 0 d mixed) mixed
  rcases (types1230_0 A B x y d).mp T with a0|b0|c0
  · exfalso
    obtain ⟨u,T1⟩ := C.exists_type_c3 F 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1230_1 A B x y u).mp T1 with a1|b1|c1
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) a0 a1
        (cert1230_AA_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 1) (n 2) d u (C.rep 1) (C.rep 2) a0 b1
        (cert1230_AB_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) a0 c1
        (cert1230_AC_c3 x y hx hy hx1 hy1 hxy)
  · exact b0
  · exfalso
    obtain ⟨u,T1⟩ := C.exists_type_c3 F 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1230_1 A B x y u).mp T1 with a1|b1|c1
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 a1
        (cert1230_CA_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 b1
        (cert1230_CB_c3 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four_c3 A B hMin (n 0) (n 1) d u (C.rep 0) (C.rep 1) c0 c1
        (cert1230_CC_c3 x y hx hy hx1 hy1 hxy)



/-- The new existence and support theorems imply the actual fixed direction
for f1000. The characteristic-three pair sum contradicts minimum atoms. -/
theorem singleton1000_impossible_c3 [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d) = 0)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1000 n) : False := by
  apply SerialFour.CharThree.singleton1000_impossible_of_types A B hMin x y n
    F.mixedPartner hSum C
  intro d mixed
  exact C.partner_types_c3 F 2 1 3 d (by decide) (by decide) (by decide) (by decide) (by decide)
    (C.partner_inactive_c3 F 2 d mixed) mixed

/-- Four-cycle: A/C partners are excluded by six checked literal serial
tableaux; the remaining single B type is impossible by the zero pair sum. -/
theorem singleton1230_impossible_c3 [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hMin : MinimumFailure A B) (F : SingletonFacts A B)
    (hSum : ∀ g : J, (∑ d : J, pairTerm (B*A) g d) = 0)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1230 n) : False := by
  exact SerialFour.CharThree.singleton1230_impossible_of_onlyB A B hMin x y n
    F.mixedPartner hSum C (fun d mixed => cycle_onlyB_zero_c3 A B hMin F x y n C d mixed)

#print axioms singleton1200_impossible_c3
#print axioms singleton1001_impossible_c3
#print axioms singleton1002_impossible_c3
#print axioms singleton1000_impossible_c3
#print axioms singleton1230_impossible_c3
end
end SerialFour.FinalCert
