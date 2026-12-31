import SerialFour.Source23Coordinates
import SerialFour.PairStrong
import SerialFour.ActualClassification
import SerialFour.RowChart
import SerialFour.CharThreeScalar

open Matrix
open scoped BigOperators
namespace SerialFour.Source23
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]
variable (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)

/-- Earlier characteristic-three structural conclusions used in this source
branch. Kept explicit so the source proof does not depend on the later
no-O theorem or any final-rank classification. -/
structure TraceInputs : Prop where
  unique : ∀ d, (B*A) d d ≠ 0 → ∀ i j, A i d * B d i ≠ 0 →
    A j d * B d j ≠ 0 → i = j
  twoA : ∀ d, (B*A) d d ≠ 0 → ∃ i j, i ≠ j ∧ A i d ≠ 0 ∧ A j d ≠ 0
  sparseB : ∀ d, (B*A) d d ≠ 0 → ∃ i, B d i = 0
  partner : ∀ d, (B*A) d d ≠ 0 → ∃ e, pairTerm (B*A) d e ≠ 0

theorem TraceInputs.chart (H : TraceInputs A B) (e : Equiv.Perm (Fin 4))
    (w : Fin 4 → K) (hw : ∀ i, w i ≠ 0) :
    TraceInputs (chartA A e w) (chartB B e w) := by
  have hg := chart_gram A B e w hw
  constructor
  · intro d ht i j hi hj
    rw [hg] at ht
    apply e.injective
    exact H.unique d ht (e i) (e j)
      ((chart_active_at_iff A B e w hw i d).mp hi)
      ((chart_active_at_iff A B e w hw j d).mp hj)
  · intro d ht
    rw [hg] at ht
    obtain ⟨i,j,hij,hi,hj⟩ := H.twoA d ht
    refine ⟨e.symm i,e.symm j,e.symm.injective.ne hij,?_,?_⟩
    · rw [chartA_apply,e.apply_symm_apply]
      exact mul_ne_zero (hw _) hi
    · rw [chartA_apply,e.apply_symm_apply]
      exact mul_ne_zero (hw _) hj
  · exact chart_no_denseB A B e w hw H.sparseB
  · intro d ht
    rw [hg] at ht ⊢
    exact H.partner d ht

/-- A genuine L atom with nonzero trace exists; no assertion of a
nonzero neutral trace mass is made. -/
theorem exists_L_traced (hAB : A*B = 1)
    (hL : ∀ d, IsL A d → (B*A) d d = y A d * Y B d) :
    ∃ a, IsL A a ∧ (B*A) a a ≠ 0 := by
  have hs := sum_yY A B hAB
  obtain ⟨a,ha⟩ : ∃ a : J, y A a * Y B a ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [Finset.sum_eq_zero (fun d _ => hn d)] at hs
    exact one_ne_zero hs.symm
  have haL : IsL A a := (mul_ne_zero_iff.mp ha).1
  exact ⟨a,haL,by rwa [hL a haL]⟩

/-- Under the two branch-specific geometric equations, every traced
label has row proportional to the normalized source row. -/
structure TracedL (d : J) : Prop where
  l : IsL A d
  Yne : Y B d ≠ 0
  Xzero : X B d = 0
  Wzero : W B d = 0
  Zzero : Z B d = 0

theorem TracedL.rows {d : J} (D : TracedL A B d) :
    B d 0 = Y B d ∧ B d 1 = - Y B d ∧ B d 2 = Y B d ∧ B d 3 = 0 := by
  have h1 := D.Xzero
  have h2 := D.Wzero
  unfold X at h1
  unfold W at h2
  exact ⟨rfl,by unfold Y; linear_combination h1,by unfold Y; linear_combination h2,D.Zzero⟩

theorem all_traced_L {g : J} {γ : K} (h : Shape A B g γ)
    (hAB : A*B=1)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hSource : ∀ d, (∃ i, A i d * B d i ≠ 0) → (B*A) d g = 0)
    (hNN : ∀ d e, (B*A) d d ≠ 0 → (B*A) e e ≠ 0 → pairTerm (B*A) d e = 0)
    (hL : ∀ d, IsL A d → (B*A) d d = y A d * Y B d)
    (hZ : ∀ d, IsL A d → (B*A) d d ≠ 0 → Z B d = 0)
    (hW : ∀ d, IsL A d → Z B d = 0 → W B d = 0) :
    ∀ d, (B*A) d d ≠ 0 → TracedL A B d := by
  obtain ⟨a,haL,haN⟩ := exists_L_traced A B hAB hL
  have haX := (L_R_disjoint A B h hPair a).resolve_left haL
  have haZ := hZ a haL haN
  have haW := hW a haL haZ
  intro d hdN
  have hdL : IsL A d := by
    by_contra hn
    have hy : y A d = 0 := not_not.mp hn
    have hne := (cross_nonzero_of_traced_pair haN hdN (hNN a d haN hdN)).1
    apply hne
    rw [gram_adapted A B,haX,haZ,haW,hy]
    ring
  have hdY : Y B d ≠ 0 := by
    rw [hL d hdL] at hdN
    exact (mul_ne_zero_iff.mp hdN).2
  exact ⟨hdL,hdY,(L_R_disjoint A B h hPair d).resolve_left hdL,
    hW d hdL (hZ d hdL hdN),hZ d hdL hdN⟩

/-- If all L have W=0, a traced L row cannot also have Z nonzero. -/
theorem viable_L_Zzero (H : TraceInputs A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hQ : ∀ d, IsL A d → W B d = 0 ∧ v A d * Z B d = 0)
    {d : J} (hd : IsL A d) (hN : (B*A) d d ≠ 0) : Z B d = 0 := by
  have hX := (L_R_disjoint A B h hPair d).resolve_left hd
  obtain ⟨hW,hvZ⟩ := hQ d hd
  have hY : Y B d ≠ 0 := by
    have he : (B*A) d d = y A d * Y B d := by
      rw [gram_adapted A B,hX,hW,mul_comm (Z B d),hvZ]
      ring
    rw [he] at hN
    exact (mul_ne_zero_iff.mp hN).2
  obtain ⟨i,hi⟩ := H.sparseB d hN
  fin_cases i
  · exact False.elim (hY hi)
  · change B d 1 = 0 at hi
    unfold X at hX
    rw [hi,add_zero] at hX
    exact False.elim (hY hX)
  · change B d 2 = 0 at hi
    unfold W at hW
    rw [hi,zero_sub,neg_eq_zero] at hW
    exact False.elim (hY hW)
  · exact hi

/-- The triple geometry in the nonviable branch rules out a traced L
with Z nonzero, using singleton activity instead of a 3t argument. -/
theorem serial_L_Zzero (H : TraceInputs A B)
    {g : J} {γ : K} (h : Shape A B g γ)
    (hPair : ∀ d, pairTerm (B*A) g d = 0)
    (hS : ∀ d, IsL A d → Z B d ≠ 0 → v A d = 0 ∧ u A d * W B d = 0)
    {d : J} (hd : IsL A d) (hN : (B*A) d d ≠ 0) : Z B d = 0 := by
  by_contra hZ
  have hX := (L_R_disjoint A B h hPair d).resolve_left hd
  obtain ⟨hv,huW⟩ := hS d hd hZ
  have ht : (B*A) d d = y A d * Y B d := by
    rw [gram_adapted A B,hX,hv,mul_comm (W B d),huW]
    ring
  have hY : Y B d ≠ 0 := (mul_ne_zero_iff.mp (ht ▸ hN)).2
  have hb0 : B d 0 ≠ 0 := hY
  have hb1 : B d 1 ≠ 0 := by
    intro hz
    unfold X at hX
    rw [hz,add_zero] at hX
    exact hY hX
  by_cases hu : u A d = 0
  · have ha2 : A 2 d = 0 := hu
    have ha3 : A 3 d = 0 := hv
    obtain ⟨i,j,hij,hi,hj⟩ := H.twoA d hN
    have ha0 : A 0 d ≠ 0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    have ha1 : A 1 d ≠ 0 := by
      intro hz
      fin_cases i <;> fin_cases j <;> simp_all
    exact (by decide : (0:Fin 4) ≠ 1)
      (H.unique d hN 0 1 (mul_ne_zero ha0 hb0) (mul_ne_zero ha1 hb1))
  · have hW := (mul_eq_zero.mp huW).resolve_left hu
    obtain ⟨i,hi⟩ := H.sparseB d hN
    fin_cases i
    · exact hb0 hi
    · exact hb1 hi
    · change B d 2 = 0 at hi
      unfold W at hW
      rw [hi,zero_sub,neg_eq_zero] at hW
      exact hb0 hW
    · exact hZ hi

/-- The one active coordinate of a traced L is among the first three;
the column has exactly that coordinate and the missing fourth row. -/
theorem traced_L_column (H : TraceInputs A B) {d : J}
    (hdN : (B*A) d d ≠ 0) (D : TracedL A B d) :
    ∃ i : Fin 4, i ≠ 3 ∧ A i d * B d i ≠ 0 ∧ A 3 d ≠ 0 ∧
      ∀ k, k ≠ i → k ≠ 3 → A k d = 0 := by
  obtain ⟨i,hiA,hiB⟩ := nonzero_trace_isActive A B hdN
  have hi3 : i ≠ 3 := by intro he; exact hiB (he.symm ▸ D.Zzero)
  obtain ⟨h0,h1,h2,h3⟩ := TracedL.rows A B D
  have hB (k : Fin 4) (hk : k ≠ 3) : B d k ≠ 0 := by
    fin_cases k <;> simp_all [D.Yne]
  have hA (k : Fin 4) (hki : k ≠ i) (hk3 : k ≠ 3) : A k d = 0 := by
    by_contra hn
    exact hki (H.unique d hdN k i (mul_ne_zero hn (hB k hk3)) (mul_ne_zero hiA hiB))
  have ha3 : A 3 d ≠ 0 := by
    obtain ⟨r,s,hrs,hr,hs⟩ := H.twoA d hdN
    intro hz
    have hr' : r = i := by
      by_contra hri
      by_cases hr3 : r = 3
      · exact hr (hr3.symm ▸ hz)
      · exact hr (hA r hri hr3)
    have hs' : s = i := by
      by_contra hsi
      by_cases hs3 : s = 3
      · exact hs (hs3.symm ▸ hz)
      · exact hs (hA s hsi hs3)
    exact hrs (hr'.trans hs'.symm)
  exact ⟨i,hi3,mul_ne_zero hiA hiB,ha3,hA⟩

end SerialFour.Source23
