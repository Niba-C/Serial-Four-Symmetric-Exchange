import SafeSerialFour.SafeCharFour
import SafeSerialFour.SingletonTypeLists
import SafeSerialFour.Cert1200
import SafeSerialFour.Cert1001
import SafeSerialFour.Cert1002
import SafeSerialFour.Cert1230

open Matrix
namespace SafeSerialFour.FinalCert
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

theorem contradiction_of_four [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (d0 d1 d2 d3 : J) {a b c d : AtomRep K}
    (h0 : HasRep A B d0 a) (h1 : HasRep A B d1 b)
    (h2 : HasRep A B d2 c) (h3 : HasRep A B d3 d)
    (cert : SerialFlag (normA ![a,b,c,d]) (normB ![a,b,c,d])) : False := by
  apply minimum_noFlag A B hMin
  apply normalized_serial_lift A B ![a,b,c,d] ![d0,d1,d2,d3] _ cert
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Chosen.xy_ne {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {x y : K} {f : Fin 4→Fin 4} {n : Fin 4→J}
    (C : Chosen A B (zxy x y) f n) :
    x≠0∧y≠0∧x-1≠0∧y-1≠0∧x-y≠0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro eq; exact (by decide : (2:Fin 4)≠0) (C.zd (show zxy x y 2=zxy x y 0 from eq))
  · intro eq; exact (by decide : (3:Fin 4)≠0) (C.zd (show zxy x y 3=zxy x y 0 from eq))
  · intro eq; exact (by decide : (2:Fin 4)≠1) (C.zd
      (show zxy x y 2=zxy x y 1 from sub_eq_zero.mp eq))
  · intro eq; exact (by decide : (3:Fin 4)≠1) (C.zd
      (show zxy x y 3=zxy x y 1 from sub_eq_zero.mp eq))
  · intro eq; exact (by decide : (2:Fin 4)≠3) (C.zd
      (show zxy x y 2=zxy x y 3 from sub_eq_zero.mp eq))

theorem singleton1200_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1200 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d0,T0⟩ := C.exists_type hMin 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d3,T3⟩ := C.exists_type hMin 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1200_0 A B x y d0).mp T0 with a0|c0
  · rcases (types1200_3 A B x y d3).mp T3 with a3|c3
    · obtain ⟨d1,T1⟩ := C.exists_type hMin 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases (types1200_1 A B x y d1).mp T1 with a1|b1|c1
      · exact contradiction_of_four A B hMin (n 0) (n 3) d0 d1 (C.rep 0) (C.rep 3) a0 a1
          (cert1200_4 x y hx hy hx1 hy1 hxy)
      · obtain ⟨d2,T2⟩ := C.exists_type hMin 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases (types1200_2 A B x y d2).mp T2 with a2|b2|c2
        · exact contradiction_of_four A B hMin (n 0) (n 3) d0 d2 (C.rep 0) (C.rep 3) a0 a2
            (cert1200_7 x y hx hy hx1 hy1 hxy)
        · exact contradiction_of_four A B hMin (n 0) (n 3) d0 d2 (C.rep 0) (C.rep 3) a0 b2
            (cert1200_8 x y hx hy hx1 hy1 hxy)
        · exact contradiction_of_four A B hMin (n 0) (n 1) d0 d2 (C.rep 0) (C.rep 1) a0 c2
            (cert1200_6 x y hx hy hx1 hy1 hxy)
      · exact contradiction_of_four A B hMin (n 0) (n 1) d0 d1 (C.rep 0) (C.rep 1) a0 c1
          (cert1200_5 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 1) d0 d3 (C.rep 0) (C.rep 1) a0 c3
        (cert1200_1 x y hx hy hx1 hy1 hxy)
  · rcases (types1200_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four A B hMin (n 0) (n 1) d0 d3 (C.rep 0) (C.rep 1) c0 a3
        (cert1200_2 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 3) d0 d3 (C.rep 0) (C.rep 3) c0 c3
        (cert1200_3 x y hx hy hx1 hy1 hxy)

theorem singleton1001_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1001 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d1,T1⟩ := C.exists_type hMin 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1001_1 A B x y d1).mp T1 with c12|c13
  · obtain ⟨d3,T3⟩ := C.exists_type hMin 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact contradiction_of_four A B hMin (n 0) (n 2) d1 d3 (C.rep 0) (C.rep 2) c12
      ((types1001_3 A B x y d3).mp T3) (cert1001_1 x y hx hy hx1 hy1 hxy)
  · obtain ⟨d0,T0⟩ := C.exists_type hMin 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (types1001_0 A B x y d0).mp T0 with c02|c03
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d1 (C.rep 0) (C.rep 2) c02 c13
        (cert1001_3 x y hx hy hx1 hy1 hxy)
    · obtain ⟨d2,T2⟩ := C.exists_type hMin 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      exact contradiction_of_four A B hMin (n 0) (n 2) d0 d2 (C.rep 0) (C.rep 2) c03
        ((types1001_2 A B x y d2).mp T2) (cert1001_2 x y hx hy hx1 hy1 hxy)

theorem singleton1002_impossible [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hMin : MinimumFailure A B)
    (x y : K) (n : Fin 4→J) (C : Chosen A B (zxy x y) f1002 n) : False := by
  obtain ⟨hx,hy,hx1,hy1,hxy⟩ := C.xy_ne
  obtain ⟨d0,T0⟩ := C.exists_type hMin 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d3,T3⟩ := C.exists_type hMin 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (types1002_0 A B x y d0).mp T0 with a0|c02|c03
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) a0 a3
        (cert1002_8 x y hx hy hx1 hy1 hxy)
    · obtain ⟨d1,T1⟩ := C.exists_type hMin 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases (types1002_1 A B x y d1).mp T1 with c12|c13
      · exact contradiction_of_four A B hMin (n 0) (n 3) d1 d0 (C.rep 0) (C.rep 3) c12 a0
          (cert1002_9 x y hx hy hx1 hy1 hxy)
      · exact contradiction_of_four A B hMin (n 0) (n 3) d1 d0 (C.rep 0) (C.rep 3) c13 a0
          (cert1002_10 x y hx hy hx1 hy1 hxy)
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c02 a3
        (cert1002_6 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c02 c3
        (cert1002_7 x y hx hy hx1 hy1 hxy)
  · rcases (types1002_3 A B x y d3).mp T3 with a3|c3
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c03 a3
        (cert1002_4 x y hx hy hx1 hy1 hxy)
    · exact contradiction_of_four A B hMin (n 0) (n 2) d0 d3 (C.rep 0) (C.rep 2) c03 c3
        (cert1002_5 x y hx hy hx1 hy1 hxy)

end
end SafeSerialFour.FinalCert
#print axioms SafeSerialFour.FinalCert.singleton1200_impossible
#print axioms SafeSerialFour.FinalCert.singleton1001_impossible
#print axioms SafeSerialFour.FinalCert.singleton1002_impossible
