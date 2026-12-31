import SafeSerialFour.SafeCharFour
import SafeSerialFour.AdjacentTwo

open scoped BigOperators
namespace SafeSerialFour
noncomputable section

variable {K : Type*} [Field K]

/-- Two labeled atoms with four target coordinates, retaining all original entries. -/
structure PairData (K : Type*) where
  a : Fin 4 → K
  b : Fin 4 → K
  c : Fin 4 → K
  d : Fin 4 → K

namespace PairData
variable (C : PairData K)

def alpha (i : Fin 4) : K := C.a i * C.b i
def beta (i : Fin 4) : K := C.c i * C.d i
def r (i : Fin 4) : K := C.a i * C.d i
def s (i : Fin 4) : K := C.c i * C.b i

def traceA : K := ∑ i, C.alpha i
def traceB : K := ∑ i, C.beta i
def crossR : K := ∑ i, C.r i
def crossS : K := ∑ i, C.s i

def gramDet : K := C.traceA * C.traceB - C.crossR * C.crossS

def minorA (i j : Fin 4) : K := C.a i * C.c j - C.c i * C.a j
def minorB (i j : Fin 4) : K := C.b i * C.d j - C.b j * C.d i

def pairWeight (i j : Fin 4) : K := C.minorA i j * C.minorB i j

def Active (i : Fin 4) : Prop := C.alpha i ≠ 0 ∨ C.beta i ≠ 0

def Reach (i j : Fin 4) : Prop := C.pairWeight i j ≠ 0 ∧ (C.Active i ∨ C.Active j)

theorem weight_expand (i j : Fin 4) :
    C.pairWeight i j = C.alpha i * C.beta j + C.alpha j * C.beta i -
      C.r i * C.s j - C.r j * C.s i := by
  unfold pairWeight minorA minorB alpha beta r s
  ring

theorem alpha_beta_eq (i : Fin 4) : C.alpha i * C.beta i = C.r i * C.s i := by
  unfold alpha beta r s
  ring

theorem sum_weight_row (i : Fin 4) :
    (∑ j, C.pairWeight i j) =
      C.alpha i * C.traceB + C.beta i * C.traceA -
      C.r i * C.crossS - C.s i * C.crossR := by
  simp_rw [weight_expand]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  unfold traceA traceB crossR crossS
  ring

theorem sum_weight :
    (∑ i, ∑ j, C.pairWeight i j) = (2:K) * C.gramDet := by
  simp_rw [sum_weight_row]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  unfold gramDet traceA traceB crossR crossS
  ring

variable {C}

theorem active_zero (hNo : ∀ i j, ¬ C.Reach i j) {i j} (ha : C.Active i ∨ C.Active j) :
    C.pairWeight i j = 0 := by
  by_contra hn
  exact hNo i j ⟨hn,ha⟩

theorem notActive_iff {i : Fin 4} : ¬ C.Active i ↔ C.alpha i = 0 ∧ C.beta i = 0 := by
  unfold Active
  push_neg
  rfl

noncomputable def inactiveR (C : PairData K) (i : Fin 4) : K := by
  classical exact if C.Active i then 0 else C.r i

noncomputable def inactiveS (C : PairData K) (i : Fin 4) : K := by
  classical exact if C.Active i then 0 else C.s i

theorem masked_weight (hNo : ∀ i j, ¬ C.Reach i j) (i j : Fin 4) :
    C.pairWeight i j = -(C.inactiveR i * C.inactiveS j) - C.inactiveR j * C.inactiveS i := by
  classical
  by_cases hi : C.Active i
  · simp [inactiveR,inactiveS,hi,active_zero hNo (Or.inl hi)]
  · by_cases hj : C.Active j
    · simp [inactiveR,inactiveS,hj,active_zero hNo (Or.inr hj)]
    · obtain ⟨ha,hb⟩ := notActive_iff.mp hi
      obtain ⟨hc,hd⟩ := notActive_iff.mp hj
      simp [weight_expand,inactiveR,inactiveS,hi,hj,ha,hb,hc,hd]

theorem gram_eq_masked [SafeCharFour K] (hNo : ∀ i j, ¬ C.Reach i j) :
    C.gramDet = -(∑ i, C.inactiveR i) * (∑ j, C.inactiveS j) := by
  have h := C.sum_weight
  simp_rw [masked_weight hNo] at h
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,←Finset.sum_mul] at h
  have h2 : (2:K) ≠ 0 := SafeCharFour.two_ne
  apply mul_left_cancel₀ h2
  calc
    (2:K) * C.gramDet =
        -(∑ i, C.inactiveR i) * (∑ j, C.inactiveS j) -
          (∑ i, C.inactiveR i) * (∑ j, C.inactiveS j) := by
      rw [← h]
      ring
    _ = _ := by ring

/-- A nonreachable, nonzero Gram pair has two distinct inactive crossing witnesses. -/
theorem inactive_crossing_witnesses [SafeCharFour K] (hNo : ∀ i j, ¬ C.Reach i j)
    (hT : C.gramDet ≠ 0) :
    ∃ i j, i ≠ j ∧ ¬ C.Active i ∧ ¬ C.Active j ∧ C.r i ≠ 0 ∧ C.s j ≠ 0 := by
  classical
  rw [gram_eq_masked hNo] at hT
  have hR : (∑ i, C.inactiveR i) ≠ 0 := by
    intro hz
    exact hT (by rw [hz]; simp)
  have hS : (∑ i, C.inactiveS i) ≠ 0 := by
    intro hz
    exact hT (by rw [hz]; simp)
  obtain ⟨i,hi⟩ : ∃ i, C.inactiveR i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hR (Fintype.sum_eq_zero _ hn)
  obtain ⟨j,hj⟩ : ∃ j, C.inactiveS j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hS (Fintype.sum_eq_zero _ hn)
  have hiN : ¬ C.Active i := by
    intro ha
    exact hi (by simp [inactiveR,ha])
  have hjN : ¬ C.Active j := by
    intro ha
    exact hj (by simp [inactiveS,ha])
  have hir : C.r i ≠ 0 := by simpa [inactiveR,hiN] using hi
  have hjs : C.s j ≠ 0 := by simpa [inactiveS,hjN] using hj
  have hne : i ≠ j := by
    intro he
    subst j
    obtain ⟨ha,hb⟩ := notActive_iff.mp hiN
    exact mul_ne_zero hir hjs ((C.alpha_beta_eq i).symm.trans (by simp [ha]))
  exact ⟨i,j,hne,hiN,hjN,hir,hjs⟩

/-- No reachable pair implies both crossing entries vanish on each active row. -/
theorem crossing_zero_of_active_of_noReach [SafeCharFour K]
    (hNo : ∀ i j, ¬ C.Reach i j) (hT : C.gramDet ≠ 0)
    {k : Fin 4} (hk : C.Active k) : C.r k = 0 ∧ C.s k = 0 := by
  obtain ⟨i,j,_,hi,hj,hr,hs⟩ := inactive_crossing_witnesses hNo hT
  obtain ⟨hia,hib⟩ := notActive_iff.mp hi
  obtain ⟨hja,hjb⟩ := notActive_iff.mp hj
  have his : C.s i = 0 := by
    have hh : C.r i * C.s i = 0 := (C.alpha_beta_eq i).symm.trans (by simp [hia])
    exact (mul_eq_zero.mp hh).resolve_left hr
  have hjr : C.r j = 0 := by
    have hh : C.r j * C.s j = 0 := (C.alpha_beta_eq j).symm.trans (by simp [hja])
    exact (mul_eq_zero.mp hh).resolve_right hs
  have h1 := active_zero hNo (i:=i) (j:=k) (Or.inr hk)
  rw [weight_expand] at h1
  simp [hia,hib,his] at h1
  have h2 := active_zero hNo (i:=j) (j:=k) (Or.inr hk)
  rw [weight_expand] at h2
  simp [hja,hjb,hjr] at h2
  exact ⟨h2.resolve_right hs,h1.resolve_left hr⟩

theorem trace_balance [SafeCharFour K] (hNo : ∀ i j, ¬ C.Reach i j)
    (hT : C.gramDet ≠ 0) {i : Fin 4} (hi : C.Active i) :
    C.alpha i * C.traceB + C.beta i * C.traceA = 0 := by
  have hh : (∑ j, C.pairWeight i j) = 0 :=
    Fintype.sum_eq_zero _ fun j => active_zero hNo (Or.inl hi)
  rw [sum_weight_row] at hh
  obtain ⟨hr,hs⟩ := crossing_zero_of_active_of_noReach hNo hT hi
  simpa [hr,hs] using hh

theorem alpha_beta_zero [SafeCharFour K] (hNo : ∀ i j, ¬ C.Reach i j)
    (hT : C.gramDet ≠ 0) (i : Fin 4) : C.alpha i * C.beta i = 0 := by
  by_cases hi : C.Active i
  · rw [alpha_beta_eq, (crossing_zero_of_active_of_noReach hNo hT hi).1, zero_mul]
  · simp [(notActive_iff.mp hi).1]

theorem second_nonzero_of_zero_sum (f : Fin 4 → K) (hSum : ∑ i, f i = 0)
    {i} (hi : f i ≠ 0) : ∃ j, j ≠ i ∧ f j ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have he : (∑ j, f j) = f i := Finset.sum_eq_single i
    (fun j _ hji => hn j hji) (by simp)
  exact hi (he ▸ hSum)

/-- Two active labels with nonzero Gram pairing determinant necessarily reach a paired row pair. -/
theorem reaches_of_both_active [SafeCharFour K] (hT : C.gramDet ≠ 0)
    (ha : ∃ i, C.alpha i ≠ 0) (hb : ∃ j, C.beta j ≠ 0) :
    ∃ i j, C.Reach i j := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hβi : C.beta i = 0 := (mul_eq_zero.mp (alpha_beta_zero hn hT i)).resolve_left hi
  have hαj : C.alpha j = 0 := (mul_eq_zero.mp (alpha_beta_zero hn hT j)).resolve_right hj
  have htB : C.traceB = 0 := by
    have hh := trace_balance hn hT (i:=i) (Or.inl hi)
    simp [hβi] at hh
    exact hh.resolve_left hi
  have htA : C.traceA = 0 := by
    have hh := trace_balance hn hT (i:=j) (Or.inr hj)
    simp [hαj] at hh
    exact hh.resolve_left hj
  obtain ⟨i',hi'ne,hi'⟩ := second_nonzero_of_zero_sum C.alpha htA hi
  obtain ⟨j',hj'ne,hj'⟩ := second_nonzero_of_zero_sum C.beta htB hj
  obtain ⟨u,v,huv,hu,hv,_,_⟩ := inactive_crossing_witnesses hn hT
  have hAinj : ∀ x y, C.alpha x ≠ 0 → C.beta y ≠ 0 → x ≠ y := by
    intro x y hx hy he
    subst y
    exact mul_ne_zero hx hy (alpha_beta_zero hn hT x)
  have hAu : ∀ x, C.alpha x ≠ 0 → x ≠ u := by
    intro x hx he
    subst x
    exact hu (Or.inl hx)
  have hAv : ∀ x, C.alpha x ≠ 0 → x ≠ v := by
    intro x hx he
    subst x
    exact hv (Or.inl hx)
  have hBu : ∀ x, C.beta x ≠ 0 → x ≠ u := by
    intro x hx he
    subst x
    exact hu (Or.inr hx)
  have hBv : ∀ x, C.beta x ≠ 0 → x ≠ v := by
    intro x hx he
    subst x
    exact hv (Or.inr hx)
  have hdis : (i≠j) ∧ (i≠j') ∧ (i'≠j) ∧ (i'≠j') :=
    ⟨hAinj i j hi hj,hAinj i j' hi hj',hAinj i' j hi' hj,hAinj i' j' hi' hj'⟩
  have hcard : ({i,i',j,j',u,v}:Finset (Fin 4)).card = 6 := by
    simp [hi'ne,Ne.symm hi'ne,hj'ne,Ne.symm hj'ne,huv, hdis.1,hdis.2.1,hdis.2.2.1,
      hdis.2.2.2,hAu i hi,hAu i' hi',hAv i hi,hAv i' hi',hBu j hj,hBu j' hj',
      hBv j hj,hBv j' hj']
  have hh := Finset.card_le_univ ({i,i',j,j',u,v}:Finset (Fin 4))
  rw [hcard,Fintype.card_fin] at hh
  omega

end PairData
end
end SafeSerialFour

#print axioms SafeSerialFour.PairData.inactive_crossing_witnesses
#print axioms SafeSerialFour.PairData.crossing_zero_of_active_of_noReach
#print axioms SafeSerialFour.PairData.reaches_of_both_active
