import SafeSerialFour.SafeCharFour
import SafeSerialFour.LocalEndpoint
import SafeSerialFour.LocalMono

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- Coefficients of the omitted actual row and column in the retained
three-dimensional endpoint chart. The two coefficient supports are disjoint
when no other row triple for these donors is bilaterally nonsingular. -/
structure OmittedSpan (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (r d : Fin 4) where
  a : Fin 3→K
  b : Fin 3→K
  left : ∀ g : Fin 3, A r (f (d.succAbove g)) =
    ∑ i : Fin 3,a i * omitA3 A f r d i g
  right : ∀ g : Fin 3, B (f (d.succAbove g)) r =
    ∑ i : Fin 3,omitB3 B f r d g i * b i
  disjoint : ∀ i,a i*b i=0

theorem omitted_span
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (f : Fin 4 ↪ J) (r d : Fin 4)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    (la : (omitA3 A f r d).det≠0) (lb : (omitB3 B f r d).det≠0)
    (only : ∀ u : Fin 4,u≠r→¬((omitA3 A f u d).det≠0 ∧ (omitB3 B f u d).det≠0)) :
    Nonempty (OmittedSpan A B f r d) := by
  let X := A.submatrix id f
  let Y := B.submatrix f id
  have hx : X.det≠0 := hA
  have hy : Y.det≠0 := hB
  obtain ⟨xa,yb⟩ := (inverse_pair_ne_zero_iff A B f hA hB r d).mpr ⟨la,lb⟩
  have xn : X⁻¹ d r≠0 := xa
  have yn : Y⁻¹ r d≠0 := yb
  let a (i : Fin 3) := -X⁻¹ d (r.succAbove i)/X⁻¹ d r
  let b (i : Fin 3) := -Y⁻¹ (r.succAbove i) d/Y⁻¹ r d
  have hhX := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hx)
  have hhY := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hy)
  constructor
  refine ⟨a,b,?_,?_,?_⟩
  · intro g
    have ne : d≠d.succAbove g := Ne.symm (Fin.succAbove_ne _ _)
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M d (d.succAbove g)) hhX
    rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ r,Matrix.one_apply_ne ne] at h
    change X⁻¹ d r * A r (f (d.succAbove g)) +
      (∑ i : Fin 3,X⁻¹ d (r.succAbove i)*omitA3 A f r d i g)=0 at h
    have e : (∑ i : Fin 3,a i*omitA3 A f r d i g)*X⁻¹ d r =
        -(∑ i : Fin 3,X⁻¹ d (r.succAbove i)*omitA3 A f r d i g) := by
      rw [Finset.sum_mul,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      field_simp [xn] <;> ring
    apply (mul_right_cancel₀ xn)
    linear_combination h-e
  · intro g
    have ne : d.succAbove g≠d := Fin.succAbove_ne _ _
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) K=>M (d.succAbove g) d) hhY
    rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ r,Matrix.one_apply_ne ne] at h
    change B (f (d.succAbove g)) r * Y⁻¹ r d +
      (∑ i : Fin 3,omitB3 B f r d g i*Y⁻¹ (r.succAbove i) d)=0 at h
    have e : (∑ i : Fin 3,omitB3 B f r d g i*b i)*Y⁻¹ r d =
        -(∑ i : Fin 3,omitB3 B f r d g i*Y⁻¹ (r.succAbove i) d) := by
      rw [Finset.sum_mul,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [b]
      field_simp [yn] <;> ring
    apply (mul_right_cancel₀ yn)
    linear_combination h-e
  · intro i
    by_contra nz
    obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp nz
    have hxa : X⁻¹ d (r.succAbove i)≠0 := by
      intro z
      exact an (by simp [a,z])
    have hyb : Y⁻¹ (r.succAbove i) d≠0 := by
      intro z
      exact bn (by simp [b,z])
    exact only (r.succAbove i) (Fin.succAbove_ne _ _)
      ((inverse_pair_ne_zero_iff A B f hA hB (r.succAbove i) d).mp ⟨hxa,hyb⟩)

theorem omitted_span_singleton
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {f : Fin 4 ↪ J} {r d : Fin 4} (S : OmittedSpan A B f r d)
    (na : ∃ g : Fin 3,A r (f (d.succAbove g))≠0)
    (nb : ∃ g : Fin 3,B (f (d.succAbove g)) r≠0) :
    (∃ c : Fin 3,∃ lmb:K,lmb≠0 ∧ ∀ g : Fin 3,
      A r (f (d.succAbove g))=lmb*omitA3 A f r d c g) ∨
    (∃ c : Fin 3,∃ lmb:K,lmb≠0 ∧ ∀ g : Fin 3,
      B (f (d.succAbove g)) r=lmb*omitB3 B f r d g c) := by
  have ap : ∃ i,S.a i≠0 := by
    by_contra! zero
    obtain ⟨g,hg⟩ := na
    exact hg (by rw [S.left]; simp [zero])
  have bp : ∃ j,S.b j≠0 := by
    by_contra! zero
    obtain ⟨g,hg⟩ := nb
    exact hg (by rw [S.right]; simp [zero])
  obtain ⟨i,ai⟩ := ap
  by_cases one : ∀ j≠i,S.a j=0
  · left
    refine ⟨i,S.a i,ai,?_⟩
    intro g
    rw [S.left,Finset.sum_eq_single i]
    · intro j _ ne; rw [one j ne,zero_mul]
    · simp
  · right
    push_neg at one
    obtain ⟨i',ine,ai'⟩ := one
    obtain ⟨j,bj⟩ := bp
    have ji : j≠i := by
      intro e
      exact mul_ne_zero ai (e ▸ bj) (S.disjoint i)
    have ji' : j≠i' := by
      intro e
      exact mul_ne_zero ai' (e ▸ bj) (S.disjoint i')
    have zero (l : Fin 3) (nl : l≠j) : S.b l=0 := by
      have h : l=i∨l=i' := by
        fin_cases l <;> fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp_all
      rcases h with e|e
      · rw [e]; exact (mul_eq_zero.mp (S.disjoint i)).resolve_left ai
      · rw [e]; exact (mul_eq_zero.mp (S.disjoint i')).resolve_left ai'
    refine ⟨j,S.b j,bj,?_⟩
    intro g
    rw [S.right,Finset.sum_eq_single j]
    · ring
    · intro l _ ne; rw [zero l ne,mul_zero]
    · simp

/-- If the omitted row retains two labels at one center in any alternative
triple and the third also retains some activity, the actual endpoint
obstruction forbids that alternative. -/
theorem omitted_unique_triple [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (hNo : ¬SerialFlag A B) (f : Fin 4 ↪ J) (r d : Fin 4)
    (hA : (A.submatrix id f).det≠0) (hB : (B.submatrix f id).det≠0)
    {g h : Fin 3} (gh : g≠h)
    (ga : A r (f (d.succAbove g))*B (f (d.succAbove g)) r≠0)
    (ha : A r (f (d.succAbove h))*B (f (d.succAbove h)) r≠0)
    (retain : ∀ u : Fin 4,u≠r→∀ l : Fin 3,
      ∃ v : Fin 4,v≠u ∧ A v (f (d.succAbove l))*B (f (d.succAbove l)) v≠0) :
    ∀ u : Fin 4,u≠r→¬((omitA3 A f u d).det≠0 ∧ (omitB3 B f u d).det≠0) := by
  intro u ur alt
  have hNR := no_localReach_of_endpoint A B hNo f hA hB u d alt.1 alt.2
  obtain ⟨i,ir⟩ := Fin.exists_succAbove_eq (Ne.symm ur)
  have all : ∀ l : Fin 3,∃ j : Fin 3,omitA3 A f u d j l*omitB3 B f u d l j≠0 := by
    intro l
    obtain ⟨v,vu,hv⟩ := retain u ur l
    obtain ⟨j,e⟩ := Fin.exists_succAbove_eq vu
    exact ⟨j,by simpa [omitA3,omitB3,Matrix.submatrix_apply,e] using hv⟩
  exact local_same_center_impossible _ _ alt.1 alt.2 hNR all (c:=i) (g:=g) (h:=h) gh
    (by simpa [omitA3,omitB3,Matrix.submatrix_apply,ir] using ga)
    (by simpa [omitA3,omitB3,Matrix.submatrix_apply,ir] using ha)

end
end SafeSerialFour
#print axioms SafeSerialFour.omitted_span
#print axioms SafeSerialFour.omitted_span_singleton
#print axioms SafeSerialFour.omitted_unique_triple
