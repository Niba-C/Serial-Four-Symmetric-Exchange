import SafeSerialFour.ActiveFourCheck00
import SafeSerialFour.ActiveFourCheck01
import SafeSerialFour.ActiveFourCheck02
import SafeSerialFour.ActiveFourCheck03
import SafeSerialFour.ActiveFourCheck10
import SafeSerialFour.ActiveFourCheck11
import SafeSerialFour.ActiveFourCheck12
import SafeSerialFour.ActiveFourCheck13
import SafeSerialFour.ActiveFourCheck20
import SafeSerialFour.ActiveFourCheck21
import SafeSerialFour.ActiveFourCheck22
import SafeSerialFour.ActiveFourCheck23

namespace SafeSerialFour.ActiveFourCert

theorem chunk_all (n m : Nat) (hn:n≤2) (hm:m<16) : chunk n m=true := by
  interval_cases n <;> interval_cases m
  · exact chunk_0_0
  · exact chunk_0_1
  · exact chunk_0_2
  · exact chunk_0_3
  · exact chunk_0_4
  · exact chunk_0_5
  · exact chunk_0_6
  · exact chunk_0_7
  · exact chunk_0_8
  · exact chunk_0_9
  · exact chunk_0_10
  · exact chunk_0_11
  · exact chunk_0_12
  · exact chunk_0_13
  · exact chunk_0_14
  · exact chunk_0_15
  · exact chunk_1_0
  · exact chunk_1_1
  · exact chunk_1_2
  · exact chunk_1_3
  · exact chunk_1_4
  · exact chunk_1_5
  · exact chunk_1_6
  · exact chunk_1_7
  · exact chunk_1_8
  · exact chunk_1_9
  · exact chunk_1_10
  · exact chunk_1_11
  · exact chunk_1_12
  · exact chunk_1_13
  · exact chunk_1_14
  · exact chunk_1_15
  · exact chunk_2_0
  · exact chunk_2_1
  · exact chunk_2_2
  · exact chunk_2_3
  · exact chunk_2_4
  · exact chunk_2_5
  · exact chunk_2_6
  · exact chunk_2_7
  · exact chunk_2_8
  · exact chunk_2_9
  · exact chunk_2_10
  · exact chunk_2_11
  · exact chunk_2_12
  · exact chunk_2_13
  · exact chunk_2_14
  · exact chunk_2_15

/-- The literal support certificate. All its input conditions will be
derived from actual matrices and the local perfect matching theorem. -/
theorem no_rows (n : Nat) (hn:n≤2) (a b c d : Row)
    (ha:a∈rows n) (hb:b∈rows n) (hc:c∈rows n) (hd:d∈rows n)
    (ha16:a.x<16) (hab:key a≤key b) (hbc:key b≤key c) (hcd:key c≤key d)
    (pab:compatible a b=true) (pac:compatible a c=true)
    (pad:compatible a d=true) (pbc:compatible b c=true)
    (pbd:compatible b d=true) (pcd:compatible c d=true)
    (h1:prefixOK n [a]=true) (h2:prefixOK n [a,b]=true)
    (h3:prefixOK n [a,b,c]=true) (h4:prefixOK n [a,b,c,d]=true) : False := by
  have H := List.all_eq_true.mp (chunk_all n a.x hn ha16) a
    (List.mem_filter.mpr ⟨ha,by simp⟩)
  have H1 : (rows n).all (step2 n a)=true := by simpa [step1,h1] using H
  have H2 := List.all_eq_true.mp H1 b hb
  have H2' : (rows n).all (step3 n a b)=true := by simpa [step2,hab,pab,h2] using H2
  have H3 := List.all_eq_true.mp H2' c hc
  have H3' : (rows n).all (step4 n a b c)=true := by simpa [step3,hbc,pac,pbc,h3] using H3
  have H4 := List.all_eq_true.mp H3' d hd
  simp [step4,hcd,pad,pbd,pcd,h4] at H4

end SafeSerialFour.ActiveFourCert

#print axioms SafeSerialFour.ActiveFourCert.no_rows
