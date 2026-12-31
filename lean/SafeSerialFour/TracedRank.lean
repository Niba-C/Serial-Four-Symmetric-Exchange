import SafeSerialFour.TightGram
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Matrix

namespace SafeSerialFour
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The actual three-label principal determinant polynomial, valid also
when labels repeat (then its value is zero). -/
def tripleTerm (P : Matrix J J K) (g h l : J) : K :=
  P g g * P h h * P l l - P g g * P h l * P l h -
  P g h * P h g * P l l + P g h * P h l * P l g +
  P g l * P h g * P l h - P g l * P h h * P l g

theorem tripleTerm_det (P : Matrix J J K) (g h l : J) :
    (P.submatrix (![g,h,l] : Fin 3 → J) ![g,h,l]).det = tripleTerm P g h l := by
  rw [Matrix.det_fin_three]
  rfl

theorem pairTerm_eq_cross {P : Matrix J J K} {g h : J}
    (hz : pairTerm P g h = 0) : P g h * P h g = P g g * P h h := by
  exact (sub_eq_zero.mp hz).symm

theorem cross_nonzero_of_traced_pair {P : Matrix J J K} {g h : J}
    (hg : P g g ≠ 0) (hh : P h h ≠ 0) (hz : pairTerm P g h = 0) :
    P g h ≠ 0 ∧ P h g ≠ 0 := by
  exact mul_ne_zero_iff.mp (by rw [pairTerm_eq_cross hz]; exact mul_ne_zero hg hh)

/-- Three traced labels with all pair and triple determinants zero obey
the rank-one rectangle identity. This is valid in every field: the
argument is (x-t)^2=0, not an order or square-root argument. -/
theorem traced_rectangle (P : Matrix J J K) (r i j : J)
    (hr : P r r ≠ 0) (hi : P i i ≠ 0) (hj : P j j ≠ 0)
    (hri : pairTerm P r i = 0) (hrj : pairTerm P r j = 0)
    (hij : pairTerm P i j = 0) (htr : tripleTerm P r i j = 0) :
    P i j * P r r = P i r * P r j := by
  let x := P r i * P i j * P j r
  let y := P r j * P j i * P i r
  let t := P r r * P i i * P j j
  have h₁ := pairTerm_eq_cross hri
  have h₂ := pairTerm_eq_cross hrj
  have h₃ := pairTerm_eq_cross hij
  have hsum : x + y = 2 * t := by
    dsimp [x,y,t]
    unfold tripleTerm at htr
    linear_combination htr + P r r * h₃ + P j j * h₁ + P i i * h₂
  have hmul : x * y = t * t := by
    dsimp [x,y,t]
    calc
      _ = (P r i * P i r) * (P i j * P j i) * (P r j * P j r) := by ring
      _ = _ := by rw [h₁,h₂,h₃]; ring
  have hsquare : (x-t)*(x-t) = 0 := by
    calc
      _ = x*(x+y-2*t) + (t*t-x*y) := by ring
      _ = 0 := by rw [hsum,hmul,sub_self,sub_self,mul_zero,add_zero]
  have hx : x = t := sub_eq_zero.mp ((mul_eq_zero.mp hsquare).elim id id)
  have hn₁ := (cross_nonzero_of_traced_pair hr hi hri).1
  have hn₂ := (cross_nonzero_of_traced_pair hr hj hrj).2
  apply mul_left_cancel₀ (mul_ne_zero hn₁ hn₂)
  calc
    _ = x * P r r := by dsimp [x]; ring
    _ = t * P r r := by rw [hx]
    _ = (P r i * P i r) * (P r j * P j r) := by rw [h₁,h₂]; dsimp [t]; ring
    _ = _ := by ring

/-- The full traced principal block has rank one when every traced pair
and triple principal determinant vanishes. The conclusion is the literal
matrix rank and an explicit rank-one factorization. -/
theorem traced_block_rank_one (P : Matrix J J K) (S : Finset J)
    (hS : S.Nonempty) (htrace : ∀ g ∈ S, P g g ≠ 0)
    (hPair : ∀ g ∈ S, ∀ h ∈ S, pairTerm P g h = 0)
    (hTriple : ∀ g ∈ S, ∀ h ∈ S, ∀ l ∈ S,
      tripleTerm P g h l = 0) :
    ∃ r ∈ S,
      P.submatrix (Subtype.val : ↥S → J) (Subtype.val : ↥S → J) =
        Matrix.vecMulVec (fun i : ↥S => P i.val r) (fun j : ↥S => P r j.val / P r r) ∧
      (P.submatrix (Subtype.val : ↥S → J) (Subtype.val : ↥S → J)).rank = 1 := by
  classical
  obtain ⟨r,hr⟩ := hS
  let M : Matrix ↥S ↥S K := P.submatrix Subtype.val Subtype.val
  have he : M = Matrix.vecMulVec (fun i : ↥S => P i.val r)
      (fun j : ↥S => P r j.val / P r r) := by
    ext i j
    change P i.val j.val = P i.val r * (P r j.val / P r r)
    have hh := traced_rectangle P r i.val j.val (htrace r hr)
      (htrace i.val i.property) (htrace j.val j.property) (hPair r hr i.val i.property)
      (hPair r hr j.val j.property) (hPair i.val i.property j.val j.property)
      (hTriple r hr i.val i.property j.val j.property)
    field_simp [htrace r hr]
    exact hh
  have hle : M.rank ≤ 1 := by rw [he]; exact Matrix.rank_vecMulVec_le _ _
  have hpos : 0 < M.rank := by
    by_contra hn
    have hz : M.rank = 0 := by omega
    have hm := matrix_eq_zero_of_rank_zero M hz
    exact htrace r hr (congrArg (fun Q : Matrix ↥S ↥S K => Q ⟨r,hr⟩ ⟨r,hr⟩) hm)
  have hM : M.rank = 1 := by omega
  exact ⟨r,hr,he,hM⟩

/-- A zero-diagonal label can connect to an entire traced block in at most
one direction, if all pertinent pair/triple Gram determinants vanish.
No statement about numerical positivity is used. -/
theorem zero_diag_one_way (P : Matrix J J K) (S : Finset J) (g : J)
    (hg : P g g = 0) (htrace : ∀ i ∈ S, P i i ≠ 0)
    (hPair : ∀ i ∈ S, ∀ j ∈ S, pairTerm P i j = 0)
    (hPairG : ∀ i ∈ S, pairTerm P g i = 0)
    (hTriple : ∀ i ∈ S, ∀ j ∈ S, tripleTerm P g i j = 0) :
    (∀ i ∈ S, P g i = 0) ∨ (∀ i ∈ S, P i g = 0) := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨⟨i,hi,hai⟩,⟨j,hj,hbj⟩⟩ := hn
  have hbi : P i g = 0 := by
    have hh := pairTerm_eq_cross (hPairG i hi)
    rw [hg,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hai
  have haj : P g j = 0 := by
    have hh := pairTerm_eq_cross (hPairG j hj)
    rw [hg,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right hbj
  have hh := hTriple i hi j hj
  unfold tripleTerm at hh
  rw [hg,hbi,haj] at hh
  simp only [zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,zero_add,add_zero] at hh
  exact mul_ne_zero (mul_ne_zero hai
    (cross_nonzero_of_traced_pair (htrace i hi) (htrace j hj) (hPair i hi j hj)).1) hbj hh

#print axioms tripleTerm_det
#print axioms traced_rectangle
#print axioms traced_block_rank_one
#print axioms zero_diag_one_way

end SafeSerialFour
