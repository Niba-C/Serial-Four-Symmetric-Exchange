import SafeSerialFour.SafeCharFour
import SafeSerialFour.Source32Coordinates
import SafeSerialFour.PrincipalCycle
import SafeSerialFour.TripleEndpoint

open Matrix
open scoped BigOperators Matrix

namespace SafeSerialFour.Source32
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

def regularCross (d e : J) : K := W B d * u A e + Z B d * v A e

/-- The absence of an L→R crossing, equivalently of any nonzero
three-cycle through g, is expressed in actual regular coordinates. -/
def NoRegularCross : Prop :=
  ∀ d p, IsL A d → IsR B p → regularCross A B d p = 0

theorem L_R_regular_cross {g d p : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hd : IsL A d) (hp : IsR B p) :
    (B*A) d p = regularCross A B d p := by
  have hX := (L_R_disjoint A B h hPair d).resolve_left hd
  have hy := (L_R_disjoint A B h hPair p).resolve_right hp
  rw [adapted_gram A B,hX,hy]
  simp [regularCross]

/-- In the no-three-cycle branch some L donor must have a nonzero
regular row. Otherwise the L/neutral trace masses 1 and 3 have vanishing
mutual cross pair, contradicting the actual traced-pair identity. -/
theorem exists_L_regular_row [SafeCharFour K] {g : J} {γ : K}
    (h : Shape A B g γ) (hAB : A*B=1)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0) :
    ∃ a : J, IsL A a ∧ (W B a ≠ 0 ∨ Z B a ≠ 0) := by
  classical
  by_contra hn
  push_neg at hn
  have htL (d : J) (hd : IsL A d) : (B*A) d d = y A d * Y B d := by
    have hX := (L_R_disjoint A B h hPair d).resolve_left hd
    obtain ⟨hW,hZ⟩ := hn d hd
    rw [adapted_gram A B,hX,hW,hZ]
    ring
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J, y A a * Y B a ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  have haN : (B*A) a a ≠ 0 := by rwa [htL a haL]
  have ht : ∑ d : J, (B*A) d d = (4:K) := gram_trace A B hAB
  have hd : ∑ d : J, ((B*A) d d - y A d * Y B d) = (3:K) := by
    rw [Finset.sum_sub_distrib,ht,hs]
    ring
  obtain ⟨b,hb⟩ : ∃ b : J, (B*A) b b - y A b * Y B b ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hd
    exact (SafeCharFour.three_ne (K:=K)) hd.symm
  have hy : y A b = 0 := by
    by_contra hn
    exact hb (by rw [htL b hn,sub_self])
  have hX : X B b = 0 := by
    by_contra hn
    exact hb (by rw [R_trace_zero A B h hSource hn,hy,zero_mul,sub_zero])
  have hbN : (B*A) b b ≠ 0 := by simpa [hy] using hb
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  obtain ⟨haW,haZ⟩ := hn a haL
  exact (cross_nonzero_of_traced_pair haN hbN (hNN a b haN hbN)).1
    (by rw [adapted_gram A B,haX,haW,haZ,hy]; ring)

/-- Elementary two-dimensional annihilator line fact, with a nonzero
first coordinate of the reference column and a nonzero second coordinate
of the reference row. -/
theorem regular_annihilator {a b c d e f x y : K}
    (hx : x ≠ 0) (hb : b ≠ 0)
    (hab : a*x+b*y=0) (hcd : a*c+b*d=0) (hef : e*x+f*y=0) :
    e*c+f*d=0 := by
  have hrel : x*d = y*c := by
    apply mul_left_cancel₀ hb
    linear_combination x*hcd-c*hab
  apply mul_left_cancel₀ hx
  linear_combination c*hef+f*hrel

/-- There is a neutral label bridging from a nonzero L regular row to
any fixed reconstructing R donor in the no-three-cycle case. This uses
a genuine Gram rank-cut contradiction, not an assumed shortest path
or numerical positivity. -/
theorem neutral_bridge [SafeCharFour K] {g q a : J} {γ : K}
    (h : Shape A B g γ) (hq : Reconstruct A B q)
    (hAB : A*B=1)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hBilateralA : ∀ d, ∃ i, A i d ≠ 0) (hBilateralB : ∀ d, ∃ i, B d i ≠ 0)
    (hNo3 : NoRegularCross A B)
    (ha : IsL A a) (haReg : W B a ≠ 0 ∨ Z B a ≠ 0) :
    ∃ p : J, IsNeutral A B p ∧ regularCross A B a p ≠ 0 ∧
      regularCross A B p q ≠ 0 := by
  classical
  have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1,hq.b2]
  have hqu : u A q ≠ 0 := by simp [u,hq.a2,hq.a1,hq.a0]
  have haq := hNo3 a q ha hqR
  have haZ : Z B a ≠ 0 := by
    intro hz
    unfold regularCross at haq
    rw [hz,zero_mul,add_zero] at haq
    exact haReg.elim (fun hw => mul_ne_zero hw hqu haq) (fun hz' => hz' hz)
  by_contra hn
  push_neg at hn
  let S : Finset J := Finset.univ.filter
    (fun e => y A e = 0 ∧ regularCross A B a e = 0)
  have hm (d : J) : d ∈ S ↔ y A d = 0 ∧ regularCross A B a d = 0 := by simp [S]
  have hgS : g ∈ S := (hm g).mpr
    ⟨by simp [y,h.a0,h.a1],by simp [regularCross,u,v,h.a1,h.a2,h.a3]⟩
  have haS : a ∉ S := fun he => ha ((hm a).mp he).1
  obtain ⟨d,hd,e,he,hde⟩ := gram_cut_nonzero A B hAB hNN hBilateralA hBilateralB S
    ⟨g,hgS⟩ ⟨a,by simp [haS]⟩
  have hdS := (Finset.mem_sdiff.mp hd).2
  obtain ⟨hey,heu⟩ := (hm e).mp he
  have hdX : X B d = 0 := by
    by_contra hx
    have hy := (L_R_disjoint A B h hPair d).resolve_right hx
    exact hdS ((hm d).mpr ⟨hy,hNo3 a d ha hx⟩)
  have hdq : regularCross A B d q = 0 := by
    by_cases hdy : y A d = 0
    · have hdu : regularCross A B a d ≠ 0 := by
        intro hz
        exact hdS ((hm d).mpr ⟨hdy,hz⟩)
      exact hn d ⟨hdy,hdX⟩ hdu
    · exact hNo3 d q hdy hqR
  have hreg : regularCross A B d e = 0 := by
    exact regular_annihilator hqu haZ haq heu hdq
  exact hde (by rw [adapted_gram A B,hdX,hey]; simpa [regularCross] using hreg)

/-- A four-cycle support with the actual possible extra entries in rows
1,2,3 still has a single nonzero Leibniz term. -/
theorem four_cycle_det_ne (M : Matrix (Fin 4) (Fin 4) K)
    (h01 : M 0 1 ≠ 0) (h12 : M 1 2 ≠ 0) (h23 : M 2 3 ≠ 0) (h30 : M 3 0 ≠ 0)
    (h00 : M 0 0 = 0) (h10 : M 1 0 = 0) (h20 : M 2 0 = 0)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) : M.det ≠ 0 := by
  let σ := Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4)
    ⟨by intro i j he; fin_cases i <;> fin_cases j <;> simp_all,
     by intro j; fin_cases j <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩⟩
  apply det_nonzero_of_unique_perm M σ
  · intro i
    fin_cases i
    · exact h30
    · exact h01
    · exact h12
    · exact h23
  · intro ρ hne
    by_contra hn
    push_neg at hn
    have hc (i : Fin 4) : i=0∨i=1∨i=2∨i=3 := by omega
    have hr0 : ρ 0 = 3 := by
      rcases hc (ρ 0) with h|h|h|h
      · exact False.elim ((hn 0) (h.symm ▸ h00))
      · exact False.elim ((hn 0) (h.symm ▸ h10))
      · exact False.elim ((hn 0) (h.symm ▸ h20))
      · exact h
    have hr1 : ρ 1 = 0 := by
      obtain ⟨i,hi⟩ := ρ.surjective 0
      rcases hc i with h|h|h|h <;> subst i
      · exact False.elim ((hn 0) (hi.symm ▸ h00))
      · exact hi
      · exact False.elim ((hn 2) (hi.symm ▸ h02))
      · exact False.elim ((hn 3) (hi.symm ▸ h03))
    have hr3 : ρ 3 = 2 := by
      have h0 : ρ 3 ≠ 0 := fun hh => (by decide : (3:Fin 4) ≠ 1) (ρ.injective (hh.trans hr1.symm))
      have h3 : ρ 3 ≠ 3 := fun hh => (by decide : (3:Fin 4) ≠ 0) (ρ.injective (hh.trans hr0.symm))
      rcases hc (ρ 3) with h|h|h|h
      · exact False.elim (h0 h)
      · exact False.elim ((hn 3) (h.symm ▸ h13))
      · exact h
      · exact False.elim (h3 h)
    have hr2 : ρ 2 = 1 := by
      have h0 : ρ 2 ≠ 0 := fun hh => (by decide : (2:Fin 4) ≠ 1) (ρ.injective (hh.trans hr1.symm))
      have h3 : ρ 2 ≠ 3 := fun hh => (by decide : (2:Fin 4) ≠ 0) (ρ.injective (hh.trans hr0.symm))
      have h2 : ρ 2 ≠ 2 := fun hh => (by decide : (2:Fin 4) ≠ 3) (ρ.injective (hh.trans hr3.symm))
      rcases hc (ρ 2) with h|h|h|h
      · exact False.elim (h0 h)
      · exact h
      · exact False.elim (h2 h)
      · exact False.elim (h3 h)
    apply hne
    apply Equiv.ext
    intro i
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3

/-- Actual viable endpoint of a reconstructing q in the no-three-cycle
case, from the neutral bridge and the unique four-cycle determinant. -/
theorem reconstruct_viable_no3 [SafeCharFour K] {g q : J} {γ : K}
    (h : Shape A B g γ) (hq : Reconstruct A B q)
    (hAB : A*B=1)
    (hPair : ∀ e, pairTerm (B*A) g e = 0)
    (hSource : ∀ e, (∃ i, A i e * B e i ≠ 0) → (B*A) e g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hA : ∀ d, ∃ i, A i d ≠ 0) (hB : ∀ d, ∃ i, B d i ≠ 0)
    (hNo3 : NoRegularCross A B) : Nonempty (PairEndpoint A B g q) := by
  obtain ⟨a,ha,haReg⟩ := exists_L_regular_row A B h hAB hPair hSource hNN
  obtain ⟨p,hp, hap,hpq⟩ := neutral_bridge A B h hq hAB hPair hNN hA hB hNo3 ha haReg
  have hqR : IsR B q := by simp [IsR,X,hq.b0,hq.b1,hq.b2]
  have haq := hNo3 a q ha hqR
  have haX := (L_R_disjoint A B h hPair a).resolve_left ha
  have hqy := (L_R_disjoint A B h hPair q).resolve_right hqR
  have hga : (B*A) g a ≠ 0 := by rw [forward_cross A B h]; exact mul_ne_zero h.gamma_ne ha
  have hap' : (B*A) a p ≠ 0 := by
    rw [adapted_gram A B,haX,hp.1]
    simpa [regularCross] using hap
  have hpq' : (B*A) p q ≠ 0 := by
    rw [adapted_gram A B,hp.2,hqy]
    simpa [regularCross] using hpq
  have hqg : (B*A) q g ≠ 0 := by rwa [backward_cross A B h]
  have hgg := shape_trace A B h
  have hag : (B*A) a g = 0 := by rwa [backward_cross A B h]
  have hpg : (B*A) p g = 0 := by rw [backward_cross A B h]; exact hp.2
  have hgp : (B*A) g p = 0 := by rw [forward_cross A B h,hp.1,mul_zero]
  have hgq : (B*A) g q = 0 := by rw [forward_cross A B h,hqy,mul_zero]
  have haq' : (B*A) a q = 0 := by rw [L_R_regular_cross A B h hPair ha hqR]; exact haq
  let f : Fin 4 → J := ![g,a,p,q]
  let M := (B*A).submatrix f f
  have hm : M.det ≠ 0 := four_cycle_det_ne M hga hap' hpq' hqg hgg hag hpg hgp hgq haq'
  have heq : M = B.submatrix f id * A.submatrix id f := rfl
  rw [heq,Matrix.det_mul] at hm
  obtain ⟨hBd,hAd⟩ := mul_ne_zero_iff.mp hm
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    exact hAd (Matrix.det_zero_of_column_eq (M:=A.submatrix id f) hn
      (fun k=>by change A k (f i) = A k (f j); rw [he]))
  let emb : Fin 4 ↪ J := ⟨f,hf⟩
  have hne : g≠q := by intro he; have hh : (0:Fin 4)=3 := hf he; omega
  exact pairEndpoint_of_range A B emb hAd hBd hne ⟨0,rfl⟩ ⟨3,rfl⟩

#print axioms exists_L_regular_row
#print axioms neutral_bridge
#print axioms four_cycle_det_ne
#print axioms reconstruct_viable_no3

end SafeSerialFour.Source32
