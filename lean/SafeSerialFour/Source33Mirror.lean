import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source33KindKCycle
import SafeSerialFour.Source33CutSaturation

open Matrix
open scoped BigOperators Matrix
namespace SafeSerialFour.Source33
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def mirrorE : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def mirrorW : Fin 4→K := ![1,1,1,-1]
def mirrorA : Matrix (Fin 4) J K := chartA A mirrorE mirrorW
def mirrorB : Matrix J (Fin 4) K := chartB B mirrorE mirrorW

theorem mirrorW_ne (i : Fin 4) : mirrorW (K:=K) i≠0 := by
  fin_cases i <;> simp [mirrorW]

@[simp] theorem mirrorA0 (d : J) : mirrorA A 0 d=A 1 d := by simp [mirrorA,mirrorE,mirrorW]
@[simp] theorem mirrorA1 (d : J) : mirrorA A 1 d=A 0 d := by simp [mirrorA,mirrorE,mirrorW]
@[simp] theorem mirrorA2 (d : J) : mirrorA A 2 d=A 2 d := by simp [mirrorA,mirrorE,mirrorW,show (Equiv.swap (0:Fin 4) 1) 2=2 from by decide]
@[simp] theorem mirrorA3 (d : J) : mirrorA A 3 d= -A 3 d := by simp [mirrorA,mirrorE,mirrorW,show (Equiv.swap (0:Fin 4) 1) 3=3 from by decide]
@[simp] theorem mirrorB0 (d : J) : mirrorB B d 0=B d 1 := by simp [mirrorB,mirrorE,mirrorW]
@[simp] theorem mirrorB1 (d : J) : mirrorB B d 1=B d 0 := by simp [mirrorB,mirrorE,mirrorW]
@[simp] theorem mirrorB2 (d : J) : mirrorB B d 2=B d 2 := by simp [mirrorB,mirrorE,mirrorW,show (Equiv.swap (0:Fin 4) 1) 2=2 from by decide]
@[simp] theorem mirrorB3 (d : J) : mirrorB B d 3= -B d 3 := by simp [mirrorB,mirrorE,mirrorW,show (Equiv.swap (0:Fin 4) 1) 3=3 from by decide]

@[simp] theorem mirrorX (d : J) : X (mirrorB B) d=X B d := by simp [X]; ring
@[simp] theorem mirrorY (d : J) : Y (mirrorB B) d=B d 1 := by simp [Y]
@[simp] theorem mirrorW' (d : J) : W (mirrorB B) d=W B d := by simp [W]
@[simp] theorem mirrorZ (d : J) : Z (mirrorB B) d= -(Z B d+X B d-W B d) := by simp [Z,X,W]; ring
@[simp] theorem mirrory (d : J) : y (mirrorA A) d= -y A d := by simp [y]; ring
@[simp] theorem mirroru (d : J) : u (mirrorA A) d=u A d-y A d+v A d := by simp [u,y,v]; ring
@[simp] theorem mirrorv (d : J) : v (mirrorA A) d= -v A d := by simp [v]

theorem mirror_shape {g : J} {γ : K} (h : Shape A B g γ) :
    Shape (mirrorA A) (mirrorB B) g (-γ) := by
  refine ⟨neg_ne_zero.mpr h.gamma_ne,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [h.a0,h.a1,h.a2,h.a3,h.b0,h.b1,h.b2,h.b3]

theorem mirror_gram : mirrorB B * mirrorA A=B*A :=
  chart_gram A B mirrorE mirrorW mirrorW_ne

theorem mirror_min (hMin : MinimumFailure A B) : MinimumFailure (mirrorA A) (mirrorB B) := by
  refine ⟨chart_identity A B hMin.1 mirrorE mirrorW mirrorW_ne,?_,hMin.2.2⟩
  intro hF
  exact minimum_noFlag A B hMin (chartFlag_lifts A B mirrorE mirrorW hF)

theorem mirror_source {g : J} (hS : ∀ d,(∃ i,A i d*B d i≠0) → (B*A) d g=0) :
    ∀ d,(∃ i,mirrorA A i d*mirrorB B d i≠0) → (mirrorB B*mirrorA A) d g=0 := by
  intro d hd
  obtain ⟨i,hi⟩ := hd
  rw [mirror_gram A B]
  exact hS d ⟨mirrorE i,(chart_active_at_iff A B mirrorE mirrorW mirrorW_ne i d).mp hi⟩

noncomputable def mirrorEndpoint [SafeCharFour K] {g p : J} (E : PairEndpoint A B g p) :
    PairEndpoint (mirrorA A) (mirrorB B) g p :=
  chartEndpoint A B mirrorE mirrorW mirrorW_ne E

/-- L has no outgoing edge except to L when both its regular
coordinates vanish. The full Gram strong connectivity then fails. -/
theorem closed_L_contradiction [SafeCharFour K] (hMin : MinimumFailure A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hProp : ∀ d, IsL A d → W B d=0 ∧ Z B d=0) : False := by
  classical
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  obtain ⟨q,hq,_⟩ := R_reconstruct A B h hMin.1 0 (by rw [h.a0]; exact one_ne_zero)
  let T := Finset.univ.filter (fun d => d=g ∨ IsL A d)
  let S := Finset.univ \ T
  have hqL : ¬IsL A q := by intro he; exact he ((L_R_disjoint A B h hgPair q).resolve_right hq)
  have hqg : q≠g := by
    intro he
    apply hq
    simp [IsR,X,he,h.b0,h.b1,h.b2]
  have hS : S.Nonempty := ⟨q,by simp [S,T,hqL,hqg]⟩
  have hT : (Finset.univ \ S).Nonempty := ⟨g,by simp [S,T]⟩
  obtain ⟨d,hd,e,he,hcross⟩ := gram_cut_nonzero A B hMin.1
    (minimum_trace_pair_zero A B hMin) (minimum_bilateral A B hMin).1
    (minimum_bilateral A B hMin).2 S hS hT
  have hd' : d=g∨IsL A d := by simpa [S,T] using hd
  have he' : y A e=0 := by
    have hh : ¬(e=g∨IsL A e) := by simpa [S,T] using he
    by_contra hn
    exact hh (Or.inr hn)
  rcases hd' with rfl|hdL
  · exact hcross (by rw [forward_cross A B h,he',mul_zero])
  · have hdX := (L_R_disjoint A B h hgPair d).resolve_left hdL
    obtain ⟨hdW,hdZ⟩ := hProp d hdL
    exact hcross (by rw [adapted_gram A B,hdX,hdW,hdZ,he']; ring)

/-- The two mirror Type K orientations cannot both occur in viable
pairs. This uses actual two quotient restrictions and L→R closure. -/
theorem two_typeK_contradiction [SafeCharFour K] (hMin : MinimumFailure A B)
    {g p : J} {γ : K} (h : Shape A B g γ) (hp : TypeK A B p)
    (hProp : KindKProperties A B)
    (hMirror : KindKProperties (mirrorA A) (mirrorB B)) : False := by
  have hgPair := minimum_zero_trace_active_all_pair_zero A B hMin g (shape_trace A B h)
    ⟨0,by simp [h.a0,h.b0,h.gamma_ne]⟩
  apply closed_L_contradiction A B hMin h
  intro d hd
  have hx := (L_R_disjoint A B h hgPair d).resolve_left hd
  have hW : W B d=0 := by
    by_contra hn
    have hA : -u A d≠0∨y A d-u A d≠0 := by
      by_contra hh
      push_neg at hh
      have hu := neg_eq_zero.mp hh.1
      exact hd (by simpa [hu] using hh.2)
    have hB : X B d-W B d≠0 := by simp [hx,hn]
    have hz := (hProp.pureB d ⟨hA,Or.inr hB⟩).resolve_right hB
    have hA' : -u (mirrorA A) d≠0∨y (mirrorA A) d-u (mirrorA A) d≠0 := by
      by_contra hh
      push_neg at hh
      have hu := neg_eq_zero.mp hh.1
      have hny : y (mirrorA A) d=0 := by simpa [hu] using hh.2
      exact hd (neg_eq_zero.mp (by simpa using hny))
    have hB0' : Z (mirrorB B) d≠0 := by simp [hz,hx,hn]
    have hB1' : X (mirrorB B) d-W (mirrorB B) d≠0 := by simpa using hB
    rcases hMirror.pureB d ⟨hA',Or.inl hB0'⟩ with hh|hh
    · exact hB0' hh
    · exact hB1' hh
  refine ⟨hW,?_⟩
  by_contra hz
  obtain ⟨hu,_,hv⟩ := typeK_L_Z A B h hp hMin.1 (minimum_noFlag A B hMin) hgPair hProp hd hz
  have hA' : y (mirrorA A) d-u (mirrorA A) d≠0 := by
    rw [mirrory,mirroru,hu,hv]
    simpa using neg_ne_zero.mpr hd
  have hh := hMirror.no21 d hA'
  simp [hx,hW] at hh
  exact hz hh

#print axioms mirror_min
#print axioms closed_L_contradiction
#print axioms two_typeK_contradiction

end SafeSerialFour.Source33
