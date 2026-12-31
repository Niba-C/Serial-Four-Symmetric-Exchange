import SerialFour.CharThreeResidualCore
import SerialFour.CharThreeResidualGram
import SerialFour.SchurLift
import SerialFour.PairViable

open Matrix
open scoped BigOperators
namespace SerialFour.CharThree
noncomputable section
variable {K J : Type} [Field K] [CharP K 3] [Fintype J] [DecidableEq J]

/-- An actual full endpoint containing the pivot and the specified second
donor gives a compatible residual triple, with the second donor first.
Both determinants are transported by the actual one-pivot identity. -/
theorem residual_compatible_of_pair_viable
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (i : Fin 4) (g d : J) (ha : A i g≠0) (hb : B g i≠0)
    (hne : g≠d) (hV : PairViable A B g d) :
    ∃ h l,Compatible3 (pivotA A i g) (pivotB B i g) d h l := by
  obtain ⟨E⟩ := pairEndpoint_of_viable hne hV
  let q : Fin 3↪Fin 4 := ⟨i.succAbove,Fin.succAbove_right_injective⟩
  let rr := consEmbedding i q (fun j=>Ne.symm (i.succAbove_ne j))
  let r : Equiv.Perm (Fin 4) := Equiv.ofBijective rr
    ⟨rr.injective,Finite.injective_iff_surjective.mp rr.injective⟩
  have hr0 : r 0=i := rfl
  have hrS (j : Fin 3) : r j.succ=i.succAbove j := rfl
  let MA := A.submatrix r E.f
  let MB := B.submatrix E.f r
  have hMA : MA.det≠0 := (row_perm_det_ne_zero (A.submatrix id E.f) r).mpr E.detA
  have hMB : MB.det≠0 := (col_perm_det_ne_zero (B.submatrix E.f id) r).mpr E.detB
  have hMA0 : MA 0 0=A i g := by change A (r 0) (E.f 0)=_;rw [hr0,E.first]
  have hMB0 : MB 0 0=B g i := by change B (E.f 0) (r 0)=_;rw [hr0,E.first]
  have hSchA := det_schur_first MA (hMA0.symm ▸ ha)
  have hSchB := det_schur_first MB (hMB0.symm ▸ hb)
  have hTail : (fun k : Fin 3=>E.f k.succ) = ![d,E.f 2,E.f 3] := by
    funext k
    fin_cases k
    · exact E.second
    · rfl
    · rfl
  have hAeq : Matrix.of (fun (p q : Fin 3)=>
      MA p.succ q.succ-(MA p.succ 0/MA 0 0)*MA 0 q.succ)=
      (pivotA A i g).submatrix id (fun k : Fin 3=>E.f k.succ) := by
    ext p q
    change A (r p.succ) (E.f q.succ)-
      (A (r p.succ) (E.f 0)/A (r 0) (E.f 0))*A (r 0) (E.f q.succ)=_
    rw [hrS,hr0,E.first] <;> rfl
  have hBeq : Matrix.of (fun (p q : Fin 3)=>
      MB p.succ q.succ-(MB p.succ 0/MB 0 0)*MB 0 q.succ)=
      (pivotB B i g).submatrix (fun k : Fin 3=>E.f k.succ) id := by
    ext p q
    change B (E.f p.succ) (r q.succ)-
      (B (E.f p.succ) (r 0)/B (E.f 0) (r 0))*B (E.f 0) (r q.succ)=
      B (E.f p.succ) (i.succAbove q)-
      B (E.f p.succ) i*(B g (i.succAbove q)/B g i)
    rw [hrS,hr0,E.first]
    ring
  refine ⟨E.f 2,E.f 3,?_⟩
  constructor
  · intro hz
    apply hMA
    have hz' : ((pivotA A i g).submatrix id ![d,E.f 2,E.f 3]).det=0 := hz
    rw [hSchA,hAeq,hTail,hz',mul_zero]
  · intro hz
    apply hMB
    have hz' : ((pivotB B i g).submatrix ![d,E.f 2,E.f 3] id).det=0 := hz
    rw [hSchB,hBeq,hTail,hz',mul_zero]

/-- Every bilateral residual donor is independent of the pivot in each
original factor; the already established traced-zero-pair lemma then gives
an actual endpoint. No general bilateral usability is assumed. -/
theorem traced_pivot_viable
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (ht : (B*A) g g≠0) (hT : ∀d,pairTerm (B*A) g d=0) :
    Viable3 (pivotA A i g) (pivotB B i g) := by
  intro d hd
  obtain ⟨⟨j,hAj⟩,⟨k,hBk⟩⟩ := hd
  have hne : g≠d := by
    intro he
    exact hAj (by rw [←he,pivotA_self A i g ha])
  have hna : ¬∃ c : K,∀ r,A r d=c*A r g := by
    rintro ⟨c,hc⟩
    apply hAj
    unfold pivotA
    rw [hc (i.succAbove j),hc i]
    field_simp [ha]
    <;> ring
  have hnb : ¬∃ c : K,∀ r,B d r=c*B g r := by
    rintro ⟨c,hc⟩
    apply hBk
    unfold pivotB
    rw [hc (i.succAbove k),hc i]
    field_simp [hb]
    <;> ring
  obtain ⟨f,hg,hd',hAf,hBf⟩ := traced_all_zeroT_pair_viable A B hAB g d ht hT hna hnb
  exact residual_compatible_of_pair_viable A B i g d ha hb hne
    ⟨f,hAf,hBf,hg,hd'⟩

/-- Exact joint API for the characteristic-three residual arguments.
All properties are derived from the genuine pivot of the original rank-four
identity frame. -/
theorem traced_pivot_residual
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (i : Fin 4) (g : J) (ha : A i g≠0) (hb : B g i≠0)
    (ht : (B*A) g g≠0) (hT : ∀d,pairTerm (B*A) g d=0) :
    let X := pivotA A i g
    let Y := pivotB B i g
    (X*Y).det≠0 ∧ (∀d,donorTrace ((X*Y)⁻¹*X) Y d=0) ∧ Viable3 X Y := by
  refine ⟨?_,traced_pivot_donorTrace_zero A B hAB i g ha hb ht hT,
    traced_pivot_viable A B hAB i g ha hb ht hT⟩
  change (pivotA A i g*pivotB B i g).det≠0
  rw [traced_pivot_det A B hAB i g ha hb]
  exact div_ne_zero ht (mul_ne_zero ha hb)

end
end SerialFour.CharThree
#print axioms SerialFour.CharThree.traced_pivot_residual
