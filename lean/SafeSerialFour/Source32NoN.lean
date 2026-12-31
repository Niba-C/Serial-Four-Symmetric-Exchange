import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source32TracedK
import SafeSerialFour.OverlapRange

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Pairing a vector in the span of two actual columns with any row of the
opposite factor. -/
theorem dot_span (w : Fin 4 → K) (g d : J) (a b : K)
    (hw : ∀ i, w i = a*A i g+b*A i d) (e : J) :
    B.mulVec w e = a*(B*A) e g+b*(B*A) e d := by
  change (∑ i, B e i * w i) = _
  simp_rw [hw]
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The low-column-rank side of the actual near-tight cut is impossible. -/
theorem tracedK_lowA_contradiction
    {g d : J} {γ : K} (h : Shape A B g γ) (hd : TracedK A B d)
    (hAB : A*B=1) (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hProp : SourceProperties A B)
    (S T : Finset J) (hcover : S∪T=Finset.univ)
    (hgs : g∈S) (hds : d∈S) (hdt : d∈T)
    (hRankA : (columnBlock A S).rank = 2) (hRankB : (rowBlock B T).rank = 3) : False := by
  let gS : ↥S := ⟨g,hgs⟩
  let dS : ↥S := ⟨d,hds⟩
  have hminor : ((columnBlock A S).submatrix (![0,3] : Fin 2 → Fin 4) ![gS,dS]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change A 0 g * A 3 d - A 0 d * A 3 g ≠ 0
    simp [h.a0,h.a3,hd.a0,hd.a3]
  obtain ⟨w,hw,hker⟩ := rank_three_kernel (rowBlock B T) hRankB
  have hmem := cover_kernel_range A B hAB S T hcover w hker
  obtain ⟨a,b,hwspan⟩ := rank_two_range_span (columnBlock A S) hRankA 0 3 gS dS hminor hmem
  have hs (i : Fin 4) : w i = a*A i g+b*A i d := hwspan i
  have hPdg : (B*A) d g = 0 := by rw [backward_cross A B h]; exact hd.neutral.2
  have hwd := congrFun hker ⟨d,hdt⟩
  change B.mulVec w d = 0 at hwd
  rw [dot_span A B w g d a b hs d,hPdg,mul_zero,zero_add] at hwd
  have hb : b = 0 := (mul_eq_zero.mp hwd).resolve_right hd.N
  have ha : a ≠ 0 := by
    intro ha0
    apply hw
    funext i
    simp [hs,ha0,hb]
  have hZeroT (t : J) (ht : t ∈ T) : (B*A) t g = 0 := by
    have hwt := congrFun hker ⟨t,ht⟩
    change B.mulVec w t = 0 at hwt
    rw [dot_span A B w g d a b hs t,hb,zero_mul,add_zero] at hwt
    exact (mul_eq_zero.mp hwt).resolve_left ha
  have hrec := column_reconstruct_cover A B hAB S T hcover g hZeroT 0
  rw [h.a0] at hrec
  obtain ⟨q,hqS,hqN⟩ : ∃ q∈S, A 0 q*(B*A) q g ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero hn] at hrec
    exact one_ne_zero hrec.symm
  obtain ⟨hqA0,hqIn⟩ := mul_ne_zero_iff.mp hqN
  have hqR : IsR B q := by
    change X B q ≠ 0
    rwa [← backward_cross A B h q]
  have hq := reconstruct_of_R A B h hPair hSource q hqR hqA0
  have hq3 := hProp.reconstruct_missing q hq
  have hmemq : (fun i => A i q) ∈ LinearMap.range (columnBlock A S).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨⟨q,hqS⟩,rfl⟩
  obtain ⟨c,e,hqe⟩ := rank_two_range_span (columnBlock A S) hRankA 0 3 gS dS hminor hmemq
  have hqspan (i : Fin 4) : A i q = c*A i g+e*A i d := hqe i
  have he0 : e = 0 := by
    have hh := hqspan 3
    rw [hq3,h.a3,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hd.a3
  have hc0 : c = 0 := by
    simpa [hq.a2,h.a2,he0] using (hqspan 2).symm
  exact hqA0 (by simp [hqspan,h.a0,hd.a0,hc0,he0])

/-- The low-row-rank side is also impossible, using actual dual
reconstruction and the traced neutral cross. -/
theorem tracedK_lowB_contradiction [SafeCharFour K]
    {g d : J} {γ : K} (h : Shape A B g γ) (hd : TracedK A B d)
    (hAB : A*B=1) (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hNN : ∀ e f, (B*A) e e ≠ 0 → (B*A) f f ≠ 0 → pairTerm (B*A) e f = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hProp : SourceProperties A B)
    (S T : Finset J) (hcover : S∪T=Finset.univ)
    (hgt : g∈T) (hdt : d∈T) (hds : d∈S)
    (hRankA : (columnBlock A S).rank = 3) (hRankB : (rowBlock B T).rank = 2) : False := by
  let gT : ↥T := ⟨g,hgt⟩
  let dT : ↥T := ⟨d,hdt⟩
  let M := (rowBlock B T).transpose
  have hM : M.rank = 2 := by rw [show M=(rowBlock B T).transpose from rfl,Matrix.rank_transpose,hRankB]
  have hminor : (M.submatrix (![0,2] : Fin 2 → Fin 4) ![gT,dT]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change B g 0 * B d 2 - B d 0 * B g 2 ≠ 0
    simp [h.b0,h.b2,h.gamma_ne,hd.b2]
  have hK : ((columnBlock A S).transpose).rank = 3 := by rw [Matrix.rank_transpose,hRankA]
  obtain ⟨w,hw,hker⟩ := rank_three_kernel _ hK
  have hAB' : B.transpose*A.transpose=1 := by rw [← Matrix.transpose_mul,hAB,Matrix.transpose_one]
  have hcover' : T∪S=Finset.univ := by rwa [Finset.union_comm]
  have hmem : w ∈ LinearMap.range M.mulVecLin :=
    cover_kernel_range B.transpose A.transpose hAB' T S hcover' w hker
  obtain ⟨a,b,hwspan⟩ := rank_two_range_span M hM 0 2 gT dT hminor hmem
  have hs (i : Fin 4) : w i = a*B g i+b*B d i := hwspan i
  have hPgd : (B*A) g d = 0 := by rw [forward_cross A B h,hd.neutral.1,mul_zero]
  have hwd := congrFun hker ⟨d,hds⟩
  change A.transpose.mulVec w d = 0 at hwd
  rw [dot_span B.transpose A.transpose w g d a b hs d,← Matrix.transpose_mul] at hwd
  change a*(B*A) g d+b*(B*A) d d=0 at hwd
  rw [hPgd,mul_zero,zero_add] at hwd
  have hb : b = 0 := (mul_eq_zero.mp hwd).resolve_right hd.N
  have ha : a ≠ 0 := by
    intro ha0
    apply hw
    funext i
    simp [hs,ha0,hb]
  have hZeroS (t : J) (ht : t ∈ S) : (B*A) g t = 0 := by
    have hwt := congrFun hker ⟨t,ht⟩
    change A.transpose.mulVec w t = 0 at hwt
    rw [dot_span B.transpose A.transpose w g d a b hs t,← Matrix.transpose_mul] at hwt
    change a*(B*A) g t+b*(B*A) d t=0 at hwt
    rw [hb,zero_mul,add_zero] at hwt
    exact (mul_eq_zero.mp hwt).resolve_left ha
  have hrec := row_reconstruct_cover A B hAB S T hcover g hZeroS 0
  rw [h.b0] at hrec
  obtain ⟨q,hqT,hqN⟩ : ∃ q∈T, (B*A) g q*B q 0 ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero hn] at hrec
    exact h.gamma_ne hrec.symm
  obtain ⟨hqOut,hqB0⟩ := mul_ne_zero_iff.mp hqN
  have hqL : IsL A q := by
    rw [forward_cross A B h] at hqOut
    exact (mul_ne_zero_iff.mp hqOut).2
  have hqB2 := hProp.L_B2_zero q hqL
  have hmemq : (fun i => B q i) ∈ LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨⟨q,hqT⟩,rfl⟩
  obtain ⟨c,e,hqe⟩ := rank_two_range_span M hM 0 2 gT dT hminor hmemq
  have hqspan (i : Fin 4) : B q i = c*B g i+e*B d i := hqe i
  have he0 : e = 0 := by
    have hh := hqspan 2
    rw [hqB2,h.b2,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hd.b2
  have hqB3 : B q 3 = 0 := by simp [hqspan,h.b3,he0]
  have hqtrace : (B*A) q q ≠ 0 := by
    rw [L_mass A B h hPair hProp q hqL]
    exact mul_ne_zero hqL hqB0
  obtain ⟨a,b,haL,haN,hbN,hbtr⟩ := trace_masses A B h hAB hPair hSource hProp
  exact (L_neutral_cross A B h hPair hNN hProp hqL hqtrace hbN hbtr).1 hqB3

/-- No traced donor is active on the A-only extra coordinate k of the
source. Both actual near-tight rank-cut possibilities are discharged. -/
theorem no_N_active_k [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hProp : SourceProperties A B)
    (d : J) (hdAct : A 2 d * B d 2 ≠ 0) : (B*A) d d = 0 := by
  by_contra hdN
  have hNo := minimum_noFlag A B hMin
  have hNN := minimum_trace_pair_zero A B hMin
  have hPair := minimum_zero_trace_active_all_pair_zero A B hMin g
    (shape_trace A B h) ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hd := tracedK_shape A B hMin h hPair hSource hProp hdN hdAct
  have hne : g≠d := by
    intro he
    exact one_ne_zero (h.a0.symm.trans (he.symm ▸ hd.a0))
  have hna : ¬ ∃ c : K, ∀ i,A i d=c*A i g := by
    rintro ⟨c,hc⟩
    have hh := hc 0
    rw [hd.a0,h.a0,mul_one] at hh
    exact hd.a2 (by simp [hc,hh.symm])
  have hnb : ¬ ∃ c : K, ∀ i,B d i=c*B g i := by
    rintro ⟨c,hc⟩
    exact hd.b2 (by rw [hc 2,h.b2,mul_zero])
  have hAbs := tracedK_absent A B h hd hNo
  have hAbsent : ∀ f : Fin 4 ↪ J, g∈Set.range f → d∈Set.range f →
      ¬ ((A.submatrix id f).det≠0 ∧ (B.submatrix f id).det≠0) := by
    intro f hg hd' hf
    exact hAbs (pairEndpoint_of_range A B f hf.1 hf.2 hne hg hd')
  obtain ⟨S,T,hcover,hinter,hra,hrb,hr⟩ :=
    minimum_absent_pair_near_tight A B hMin g d hna hnb hAbsent
  have hgST : g∈S∩T := by rw [hinter]; simp
  have hdST : d∈S∩T := by rw [hinter]; simp
  obtain ⟨hgs,hgt⟩ := Finset.mem_inter.mp hgST
  obtain ⟨hds,hdt⟩ := Finset.mem_inter.mp hdST
  by_cases hRa : (columnBlock A S).rank = 2
  · exact tracedK_lowA_contradiction A B h hd hMin.1 hPair hSource hProp
      S T hcover hgs hds hdt hRa (by omega)
  · exact tracedK_lowB_contradiction A B h hd hMin.1 hPair hNN hSource hProp
      S T hcover hgt hdt hds (by omega) (by omega)

#print axioms dot_span
#print axioms tracedK_lowA_contradiction
#print axioms tracedK_lowB_contradiction
#print axioms no_N_active_k

end SafeSerialFour.Source32
