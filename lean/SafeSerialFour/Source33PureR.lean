import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source33KindKFinish

open Matrix
namespace SafeSerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

structure PureR (p : J) : Prop where
  a0 : A 0 p=0
  a1 : A 1 p=0
  a2 : A 2 p≠0
  a3 : A 3 p=0
  b2 : B p 2=0

theorem viable_R_pure [SafeCharFour K] (hMin : MinimumFailure A B)
    {g p : J} {γ : K} (h : Shape A B g γ) (hpR : IsR B p)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (E : PairEndpoint A B g p) : PureR A B p := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have h0 : A 0 p=0 := by
    by_contra hn
    rcases viable_R_first A B h E (minimum_noFlag A B hMin) hgPair hSource hpR hn with hh|hh
    · exact typeS_not_viable A B hMin h hh hSource E
    · exact typeK_impossible A B hMin h hh hSource E
  have h1 : A 1 p=0 := by
    by_contra hn
    let A' := mirrorA A
    let B' := mirrorB B
    have hMin' := mirror_min A B hMin
    have hShape' := mirror_shape A B h
    have hSource' := mirror_source A B hSource
    have hPair' : ∀ d,pairTerm (B'*A') g d=0 := by intro d; rw [show B'*A'=B*A from mirror_gram A B]; exact hgPair d
    have hpR' : IsR B' p := by simpa [IsR,B'] using hpR
    have h0' : A' 0 p≠0 := by simpa [A'] using hn
    have E' := mirrorEndpoint A B E
    rcases viable_R_first A' B' hShape' E' (minimum_noFlag A' B' hMin') hPair' hSource' hpR' h0' with hh|hh
    · exact typeS_not_viable A' B' hMin' hShape' hh hSource' E'
    · exact typeK_impossible A' B' hMin' hShape' hh hSource' E'
  obtain ⟨h2,h3,hB2⟩ := viable_R_pure_if_offS A B h hgPair hSource (minimum_bilateral A B hMin).1 hpR h0 h1
  exact ⟨h0,h1,h2,h3,hB2⟩

theorem pureR_single [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (f : Fin 4↪J) (hfA : (A.submatrix id f).det≠0) (hfB : (B.submatrix f id).det≠0)
    (hgf : g∈Set.range f) (i j : Fin 4) (hi : IsR B (f i)) (hj : IsR B (f j)) : f i=f j := by
  obtain ⟨E⟩ := pairEndpoint_of_range A B f hfA hfB (R_ne_g A B h hi) hgf ⟨i,rfl⟩
  obtain ⟨F⟩ := pairEndpoint_of_range A B f hfA hfB (R_ne_g A B h hj) hgf ⟨j,rfl⟩
  have hp := viable_R_pure A B hMin h hi hSource E
  have hq := viable_R_pure A B hMin h hj hSource F
  by_contra hn
  apply full_col_no_parallel A f hfA ⟨i,rfl⟩ ⟨j,rfl⟩ hn
  refine ⟨A 2 (f j)/A 2 (f i),?_⟩
  intro k
  fin_cases k <;> simp [hp.a0,hp.a1,hp.a3,hq.a0,hq.a1,hq.a3] <;> field_simp [hp.a2]

/-- If R has A3=0, it must be viable with g. The alternative near-tight
cut would place its selected pure R column in span(g,q), contradicting
the saturated column side of the actual endpoint. -/
theorem R_A3_zero_viable [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (ha3 : A 3 q=0) : Nonempty (PairEndpoint A B g q) := by
  by_contra hn
  have hAbs : IsEmpty (PairEndpoint A B g q) := ⟨fun E=>hn ⟨E⟩⟩
  obtain ⟨C⟩ := RCut_exists A B hMin h hSource hq hAbs (pureR_single A B hMin h hSource)
  obtain ⟨E⟩ := pairEndpoint_of_range A B C.f C.detA C.detB (R_ne_g A B h C.pR) C.gf C.pf
  have hp := viable_R_pure A B hMin h C.pR hSource E
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  have hqy := (L_R_disjoint A B h hgPair q).resolve_right hq
  have haEq : A 0 q=A 1 q := by simpa [y,ha3,sub_eq_zero] using hqy
  have hu : u A q≠0 := by
    by_contra he
    have huEq : A 2 q=A 1 q := sub_eq_zero.mp he
    apply (R_independent_of_g A B h (minimum_bilateral A B hMin).1 hSource hq).1
    refine ⟨A 1 q,fun i=>?_⟩
    fin_cases i <;> simp [h.a0,h.a1,h.a2,h.a3,ha3,haEq,huEq]
  let b := A 2 C.p/u A q
  let a := -(b*A 1 q)
  apply C.p_not_span A B h
  refine ⟨a,b,?_⟩
  intro i
  fin_cases i
  · simp [a,hp.a0,h.a0,haEq]
  · simp [a,hp.a1,h.a1]
  · simp [a,hp.a2,h.a2,b,u] at *
    field_simp [show A 2 q-A 1 q≠0 from hu]
    <;> ring
  · simp [a,hp.a3,h.a3,ha3]

theorem R_offS_A3 [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hS : A 0 q≠0∨A 1 q≠0) : A 3 q≠0 := by
  intro he
  obtain ⟨E⟩ := R_A3_zero_viable A B hMin h hSource hq he
  have hp := viable_R_pure A B hMin h hq hSource E
  exact hS.elim (fun hh=>hh hp.a0) (fun hh=>hh hp.a1)

theorem R_offS_absent [SafeCharFour K] (hMin : MinimumFailure A B)
    {g q : J} {γ : K} (h : Shape A B g γ)
    (hSource : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0)
    (hq : IsR B q) (hS : A 0 q≠0∨A 1 q≠0) : IsEmpty (PairEndpoint A B g q) :=
  ⟨fun E=>let hp:=viable_R_pure A B hMin h hq hSource E
          hS.elim (fun hh=>hh hp.a0) (fun hh=>hh hp.a1)⟩

#print axioms viable_R_pure
#print axioms R_A3_zero_viable

end SafeSerialFour.Source33
