import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source23Coordinates

open scoped BigOperators Matrix

namespace SafeSerialFour.Source23

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Exact final contradiction in the viable-reconstructing-R branch of
the source A2/B3 proof, once the paired quotient has forced W=0 and vZ=0
on all L atoms. -/
theorem quotient_trace_contradiction [SafeCharFour K]
    (hAB : A*B=1) {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0)
    (hQuotient : ∀ d, IsL A d → W B d = 0 ∧ v A d * Z B d = 0) : False := by
  have htL (d : J) (hd : IsL A d) : (B*A) d d = y A d * Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hd
    obtain ⟨hW,hvZ⟩ := hQuotient d hd
    rw [gram_adapted A B,hX,hW,zero_mul,zero_add,zero_mul,add_zero,mul_comm (Z B d),hvZ,
      add_zero,mul_comm]
  obtain ⟨a,b,haL,haN,⟨hby,hbX⟩,hbN⟩ :=
    exists_L_N_and_neutral_N A B hAB h hPair hSource htL
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  have haW := (hQuotient a haL).1
  have hab : (B*A) a b ≠ 0 := (cross_nonzero_of_traced_pair haN hbN (hNN a b haN hbN)).1
  have he : (B*A) a b = Z B a * v A b := by
    rw [gram_adapted A B,haX,haW,hby]
    ring
  rw [he] at hab
  have haZ : Z B a ≠ 0 := (mul_ne_zero_iff.mp hab).1
  have haY : Y B a ≠ 0 := by
    rw [htL a haL] at haN
    exact (mul_ne_zero_iff.mp haN).2
  obtain ⟨i,hi⟩ := hNoDenseB a haN
  fin_cases i
  · exact haY hi
  · change B a 1 = 0 at hi
    unfold X at haX
    rw [hi,add_zero] at haX
    exact haY haX
  · change B a 2 = 0 at hi
    unfold W at haW
    rw [hi,zero_sub,neg_eq_zero] at haW
    exact haY haW
  · exact haZ hi

/-- The actual scalar implication needed in the second branch: an L
atom with Z≠0 and v=0,uW=0 cannot be traced, since it would be dense in
B or have too few nonzero A coordinates for one/two active slots. -/
theorem L_with_Z_trace_zero [SafeCharFour K]
    (hMin : MinimumFailure A B) (hReach : ReachAtMostOneA A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0)
    (hNoPureA : ∀ d, (B*A) d d ≠ 0 →
      ∃ i j : Fin 4, i ≠ j ∧ A i d ≠ 0 ∧ A j d ≠ 0)
    {d : J} (hd : IsL A d) (hZ : Z B d ≠ 0)
    (hv : v A d = 0) (huW : u A d * W B d = 0) :
    (B*A) d d = 0 := by
  have hX := (L_R_disjoint A B h hPair d).resolve_left hd
  have ht : (B*A) d d = y A d * Y B d := by
    rw [gram_adapted A B,hX,hv,mul_comm (W B d),huW]
    ring
  by_contra hN
  have hY : Y B d ≠ 0 := (mul_ne_zero_iff.mp (ht ▸ hN)).2
  have hB0 : B d 0 ≠ 0 := hY
  have hB1 : B d 1 ≠ 0 := by
    intro hz
    unfold X at hX
    rw [hz,add_zero] at hX
    exact hY hX
  by_cases hu : u A d = 0
  · have hA2 : A 2 d = 0 := hu
    have hA3 : A 3 d = 0 := hv
    obtain ⟨i,j,hij,hi,hj⟩ := hNoPureA d hN
    have ha0 : A 0 d ≠ 0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    have ha1 : A 1 d ≠ 0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨p,_,hp,_,_,_⟩ := nonzero_trace_multiply_active_shape A B hMin hReach
      d hN (r:=0) (s:=1) (by decide) (mul_ne_zero ha0 hB0) (mul_ne_zero ha1 hB1)
    obtain ⟨k,l,_,hk0,hk1,_,_,hAk,_,_,_,_,_,_,_,_⟩ := hp.witness
    fin_cases k <;> simp_all
  · have hW := (mul_eq_zero.mp huW).resolve_left hu
    obtain ⟨i,hi⟩ := hNoDenseB d hN
    fin_cases i
    · exact hB0 hi
    · exact hB1 hi
    · change B d 2 = 0 at hi
      unfold W at hW
      rw [hi,zero_sub,neg_eq_zero] at hW
      exact hB0 hW
    · exact hZ hi

/-- Final contradiction for the repaired A2/B3 source orientation:
the two geometric premises express (i) the triple-prefix consequence for
L labels with Z≠0 and (ii) the absent reconstructing partner's cross
equation. The latter gives W=0 when Z=0 and supplies the final mass
contradiction. Both are actual entries of the frame. -/
theorem serial_trace_contradiction [SafeCharFour K]
    (hMin : MinimumFailure A B) (hReach : ReachAtMostOneA A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hNoDenseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0)
    (hNoPureA : ∀ d, (B*A) d d ≠ 0 →
      ∃ i j : Fin 4, i ≠ j ∧ A i d ≠ 0 ∧ A j d ≠ 0)
    (hSerial : ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0)
    (q : J) (hq : u A q ≠ 0)
    (hAbsent : ∀ d, IsL A d → W B d * u A q + Z B d * v A q = 0) : False := by
  have hL0 (d : J) (hd : IsL A d) (hZ : Z B d = 0) : W B d = 0 := by
    have he := hAbsent d hd
    rw [hZ,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hq
  have htL (d : J) (hd : IsL A d) : (B*A) d d = y A d * Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hd
    by_cases hz : Z B d = 0
    · rw [gram_adapted A B,hX,hz,hL0 d hd hz]
      ring
    · obtain ⟨hv,huW⟩ := hSerial d hd hz
      rw [gram_adapted A B,hX,hv,mul_comm (W B d),huW]
      ring
  obtain ⟨a,b,haL,haN,⟨hby,hbX⟩,hbN⟩ :=
    exists_L_N_and_neutral_N A B hMin.1 h hPair hSource htL
  have haZ : Z B a = 0 := by
    by_contra hn
    obtain ⟨hv,huW⟩ := hSerial a haL hn
    exact haN (L_with_Z_trace_zero A B hMin hReach h hPair hNoDenseB hNoPureA haL hn hv huW)
  have haW := hL0 a haL haZ
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  have hab : (B*A) a b ≠ 0 := (cross_nonzero_of_traced_pair haN hbN (hNN a b haN hbN)).1
  exact hab (by rw [gram_adapted A B,haX,haW,haZ,hby]; ring)

#print axioms quotient_trace_contradiction
#print axioms L_with_Z_trace_zero
#print axioms serial_trace_contradiction

end SafeSerialFour.Source23
