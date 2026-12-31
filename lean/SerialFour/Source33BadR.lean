import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33PureR

open Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure BadR (q : J) : Prop where
  R : IsR B q
  a0 : A 0 q≠0
  a1 : A 1 q=0
  a2 : A 2 q=0
  a3 : A 3 q= -A 0 q
  b0 : B q 0=0
  b2 : B q 2≠0
  b3 : B q 3=0

theorem badR_orientation [CharP K 3] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hb2 : B q 2≠0) :
    BadR A B q ∨ BadR (mirrorA A) (mirrorB B) q := by
  have hI := R_inactive A B h hSource hq
  have ha2 := (mul_eq_zero.mp (hI 2)).resolve_right hb2
  have ha3 : A 3 q≠0 := by
    intro he
    obtain ⟨E⟩ := R_A3_zero_viable A B hMin h hSource hq he
    exact hb2 (viable_R_pure A B hMin h hq hSource E).b2
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hqy := (L_R_disjoint A B h hgPair q).resolve_right hq
  have hS : A 0 q≠0∨A 1 q≠0 := by
    by_contra hn
    push_neg at hn
    exact ha3 (by simpa [y,hn.1,hn.2] using hqy)
  obtain ⟨C⟩ := RCut_exists A B hMin h hSource hq
    (R_offS_absent A B hMin h hSource hq hS) (pureR_single A B hMin h hSource)
  have hpure : PureR A B C.p := by
    obtain ⟨E⟩ := pairEndpoint_of_range A B C.f C.detA C.detB (R_ne_g A B h C.pR) C.gf C.pf
    exact viable_R_pure A B hMin h C.pR hSource E
  have hRank : (columnBlock A C.S).rank=2 := by
    by_contra hn
    have hR1:=C.rankA
    have hR2:=C.rankB
    have hR3:=C.rankSum
    obtain ⟨a,b,hs⟩ := C.lowB_span A B h (by omega)
    exact hb2 (by simp [hs,h.b2,hpure.b2])
  obtain ⟨d,a,b,hb,_,_,_,_,hdNeu,hspan,⟨E⟩⟩ := C.lowA_pick A B h hMin hSource hq hRank
  have hd3 : A 3 d≠0 := by simp [hspan,h.a3,hb,ha3]
  obtain ⟨_,hGeom⟩ := neutral_selected_geometry A B h E (minimum_noFlag A B hMin)
    hSource (minimum_bilateral A B hMin).2 hdNeu hd3
  rcases hGeom with hh|hh
  · have ha1 : A 1 q=0 := by
      have he := hh.2.2.2
      rw [hspan 2,hspan 1,h.a1,h.a2,ha2,mul_zero,add_zero] at he
      have hz : b*A 1 q=0 := by linear_combination -he
      exact (mul_eq_zero.mp hz).resolve_left hb
    have ha0 := hS.resolve_right (not_ne_iff.mpr ha1)
    have ha3eq : A 3 q= -A 0 q := by unfold y at hqy; rw [ha1,sub_zero] at hqy; linear_combination hqy
    exact Or.inl ⟨hq,ha0,ha1,ha2,ha3eq,(mul_eq_zero.mp (hI 0)).resolve_left ha0,hb2,
      (mul_eq_zero.mp (hI 3)).resolve_left ha3⟩
  · have ha0 : A 0 q=0 := by
      have he := hh.2.2.2
      rw [hspan 2,hspan 0,h.a0,h.a2,ha2,mul_zero,add_zero] at he
      have hz : b*A 0 q=0 := by linear_combination -he
      exact (mul_eq_zero.mp hz).resolve_left hb
    have ha1 := hS.resolve_left (not_ne_iff.mpr ha0)
    have ha3eq : A 3 q=A 1 q := by unfold y at hqy; rw [ha0,zero_sub] at hqy; linear_combination hqy
    exact Or.inr ⟨by simpa [IsR] using hq,by simpa using ha1,by simp [ha0],by simp [ha2],
      by simp [ha3eq],by simp [(mul_eq_zero.mp (hI 1)).resolve_left ha1],by simpa using hb2,
      by simp [(mul_eq_zero.mp (hI 3)).resolve_left ha3]⟩

structure BadRWitness (g q d : J) : Prop where
  N : (B*A) d d≠0
  a0 : A 0 d≠0
  a1 : A 1 d=0
  a2 : A 2 d=0
  a3 : A 3 d= -A 0 d
  b0 : B d 0≠0
  b1 : B d 1=0
  b2 : B d 2= -B d 0
  b3 : B d 3=0
  spanQ : ∀ e,(B*A) e q≠0 → ∃ a b : K,∀ i,A i e=a*A i g+b*A i q
  proportional : ∃ b : K,b≠0 ∧ ∀ i,A i d=b*A i q


end SerialFour.Source33
