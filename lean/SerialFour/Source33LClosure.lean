import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.Source33PureCycle

open Matrix
open scoped BigOperators Matrix
namespace SerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- A fixed L donor with nonzero W forces the same orientation in every
viable R. In the Z=0 orientation the other row triple is feasible. -/
theorem viable_R_Z_same [CharP K 3] (hMin : MinimumFailure A B)
    {g d p : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0)
    (hd : IsL A d) (hW : W B d≠0) (hpR : IsR B p) (hpZ : Z B p=0)
    (E : PairEndpoint A B g p) :
    ∀ e,IsR B e → PairEndpoint A B g e → Z B e=0 := by
  have hp := viable_R_pure A B hMin h hpR hSource E
  have he : B p 3+B p 1≠0 := by
    have hz := sub_eq_zero.mp hpZ
    rw [hz]
    simpa [IsR,X,hp.b2] using hpR
  have hc := pureR_L_cycle A B hMin h hp hd hW hpR
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
  intro e heR F
  by_contra hz
  have heP := viable_R_pure A B hMin h heR hSource F
  have hc' := pureR_L_cycle A B hMin h heP hd hW heR
  have h1 := (hc.2.2.2 he).2
  have h0 := (hc'.2.2.1 hz).2
  unfold Z at h0
  unfold X at hx
  apply hW
  unfold W
  linear_combination hx+h0-h1

structure LShapeW (d : J) : Prop where
  a3 : A 3 d≠0
  a2 : A 2 d=A 1 d
  b0 : B d 0= -B d 2
  b1 : B d 1=0
  b2 : B d 2≠0
  b3 : B d 3=0

theorem L_W_shape [CharP K 3] (hMin : MinimumFailure A B)
    {g d p : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0)
    (hd : IsL A d) (hW : W B d≠0) (hpR : IsR B p) (hpZ : Z B p=0)
    (E : PairEndpoint A B g p) : LShapeW A B d := by
  have hp := viable_R_pure A B hMin h hpR hSource E
  have he : B p 3+B p 1≠0 := by rw [sub_eq_zero.mp hpZ]; simpa [IsR,X,hp.b2] using hpR
  have hc := pureR_L_cycle A B hMin h hp hd hW hpR
  obtain ⟨hd2,hdB3⟩ := hc.2.2.2 he
  have hdA3 := hc.2.1
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
  have hB1 : B d 1=0 := by
    by_contra hn
    have hB3 : B d 3≠0 := by rw [hdB3]; exact neg_ne_zero.mpr hn
    obtain ⟨i,hi⟩ := (minimum_all_no_dense A B hMin d).2
    have hB0 : B d 0=0 := by fin_cases i <;> simp_all [W]
    obtain ⟨q,h4⟩ := hc.1
    have hne : g≠d := by
      intro hh
      exact hd (by simp [IsL,y,←hh,h.a0,h.a1,h.a3])
    let f : Fin 4→J := ![g,d,p,q]
    have hf : Function.Injective f := by
      intro i j he
      by_contra hn'
      exact h4.1 (Matrix.det_zero_of_column_eq (M:=A.submatrix id f) hn' (fun k=>by change A k (f i)=A k (f j); rw [he]))
    let F : Fin 4↪J := ⟨f,hf⟩
    obtain ⟨F'⟩ := pairEndpoint_of_range A B F h4.1 h4.2 hne ⟨0,rfl⟩ ⟨1,rfl⟩
    exact active3_not_viable A B h F' (minimum_noFlag A B hMin) hSource hdA3 hB3
  have hB3 : B d 3=0 := by rw [hdB3,hB1,neg_zero]
  have hB0 : B d 0= -B d 2 := by unfold X at hx; rw [hB1,add_zero] at hx; linear_combination hx
  exact ⟨hdA3,hd2,hB0,hB1,hW,hB3⟩

/-- With Z=0 for all viable R, reconstruction on row 1 and the original
near-tight rank cut force all traced donor columns into one plane on
which y vanishes. -/
theorem L_no_N_of_viable_R_Z [CharP K 3] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ e,(∃ i,A i e*B e i≠0) → (B*A) e g=0)
    (hZ : ∀ p, IsR B p → PairEndpoint A B g p → Z B p=0) :
    ∀ d, IsL A d → (B*A) d d=0 := by
  obtain ⟨q,hq,ha1⟩ := R_reconstruct A B h hMin.1 1 (by rw [h.a1]; exact one_ne_zero)
  have ha3 := R_offS_A3 A B hMin h hSource hq (Or.inr ha1)
  have hI := R_inactive A B h hSource hq
  have hb1 := (mul_eq_zero.mp (hI 1)).resolve_left ha1
  have hb3 := (mul_eq_zero.mp (hI 3)).resolve_left ha3
  have hb2 := no_R_B2 A B hMin h hSource q hq
  have hb0 : B q 0≠0 := by simpa [IsR,X,hb1,hb2] using hq
  have ha0 := (mul_eq_zero.mp (hI 0)).resolve_right hb0
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hqy := (L_R_disjoint A B h hgPair q).resolve_right hq
  have ha3eq : A 3 q=A 1 q := by unfold y at hqy; rw [ha0,zero_sub] at hqy; linear_combination hqy
  obtain ⟨C⟩ := RCut_exists A B hMin h hSource hq
    (R_offS_absent A B hMin h hSource hq (Or.inr ha1)) (pureR_single A B hMin h hSource)
  obtain ⟨F⟩ := pairEndpoint_of_range A B C.f C.detA C.detB (R_ne_g A B h C.pR) C.gf C.pf
  have hCpZ := hZ C.p C.pR F
  have hRank : (columnBlock A C.S).rank=2 := by
    by_contra hn
    have hRa:=C.rankA
    have hRb:=C.rankB
    have hsum:=C.rankSum
    obtain ⟨a,b,hspan⟩ := C.lowB_span A B h (by omega)
    have h0 := hspan 0
    have h3 := hspan 3
    rw [h.b0] at h0
    rw [hb3,h.b3,sub_eq_zero.mp hCpZ] at h3
    exact hb0 (by linear_combination h0-h3)
  obtain ⟨d,a,b,hb,_,_,_,_,hdNeu,hspan,⟨E⟩⟩ :=
    C.lowA_pick A B h hMin hSource hq hRank
  have hd3 : A 3 d=b*A 1 q := by simp [hspan,h.a3,ha3eq]
  have hd0 : A 0 d=a := by simp [hspan,h.a0,ha0]
  have hd1 : A 1 d=a+b*A 1 q := by simp [hspan,h.a1]
  have hbx : b*A 1 q≠0 := mul_ne_zero hb ha1
  obtain ⟨hB3,hGeom⟩ := neutral_selected_geometry A B h E (minimum_noFlag A B hMin)
    hSource (minimum_bilateral A B hMin).2 hdNeu (by rwa [hd3])
  have hdN : (B*A) d d≠0 := by
    rcases hGeom with hh|hh
    · rw [Matrix.mul_apply,Fin.sum_univ_four,hd0,hh.2.1,hh.2.2.1,hh.2.2.2,hd1,hB3]
      simp only [zero_mul,zero_add,add_zero]
      intro he
      apply mul_ne_zero (neg_ne_zero.mpr hh.1) hbx
      linear_combination he
    · rw [Matrix.mul_apply,Fin.sum_univ_four,hh.2.1,hh.2.2.1,hh.2.2.2,hd0,hd1,hB3]
      simp only [zero_mul,zero_add,add_zero]
      intro he
      apply mul_ne_zero hh.1 hbx
      linear_combination he
  intro e heL
  by_contra heN
  have hed := (cross_nonzero_of_traced_pair heN hdN (minimum_trace_pair_zero A B hMin e d heN hdN)).1
  have heg : (B*A) e g=0 := by
    obtain ⟨i,hiA,hiB⟩ := nonzero_trace_isActive A B heN
    exact hSource e ⟨i,mul_ne_zero hiA hiB⟩
  have heq : (B*A) e q≠0 := by
    intro hz
    apply hed
    rw [Matrix.mul_apply]
    simp_rw [hspan,mul_add]
    rw [Finset.sum_add_distrib]
    have H (c : K) (j : J) : (∑ i : Fin 4,B e i*(c*A i j))=c*(B*A) e j := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [H,H,heg,hz,mul_zero,mul_zero,add_zero]
  have heS := C.lowA_annihilator A B h hMin hSource hq hRank e heq
  obtain ⟨c,z,heSpan⟩ := C.lowA_span A B h
    (R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq).1 hRank e heS
  have heY : y A e=0 := by
    unfold y
    rw [heSpan 0,heSpan 1,heSpan 3,h.a0,h.a1,h.a3]
    unfold y at hqy
    linear_combination z*hqy
  exact heL heY

#print axioms L_W_shape
#print axioms L_no_N_of_viable_R_Z

end SerialFour.Source33
