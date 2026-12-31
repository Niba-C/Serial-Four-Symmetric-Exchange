import SafeSerialFour.SafeCharFour
import SafeSerialFour.RankTwo

open Matrix
open scoped BigOperators

namespace SafeSerialFour
noncomputable section

variable {K R D E : Type*} [Field K] [Fintype R] [Fintype D] [Fintype E]

/-- Pairing the same two linear functionals across an atom sum. -/
theorem sum_linear_atoms (A : Matrix R D K) (B : Matrix D R K)
    (p q : R → K) :
    (∑ d, (∑ i, p i * A i d) * (∑ j, B d j * q j)) =
      ∑ i, p i * (∑ j, (A*B) i j * q j) := by
  let L : Matrix Unit R K := fun _ i => p i
  let M : Matrix R Unit K := fun j _ => q j
  have he : (L*A)*(B*M) = L*((A*B)*M) := by
    simp only [Matrix.mul_assoc]
  have h := congrArg (fun C : Matrix Unit Unit K => C () ()) he
  simp_rw [Matrix.mul_apply] at h ⊢
  simpa [L, M] using h

variable {J : Type*} [Fintype J]

def weight2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (g h : J) : K :=
  detA2 A g h * detB2 B g h

def extWeight2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (g : J) (a b : Fin 2 → K) : K :=
  (A 0 g * a 1 - a 0 * A 1 g) * (B g 0 * b 1 - B g 1 * b 0)

theorem sum_weight2_fixed (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (g : J) :
    (∑ h, weight2 A B g h) =
      A 1 g * B g 1 * (A*B) 0 0 - A 1 g * B g 0 * (A*B) 0 1 -
      A 0 g * B g 1 * (A*B) 1 0 + A 0 g * B g 0 * (A*B) 1 1 := by
  let p : Fin 2 → K := ![-A 1 g, A 0 g]
  let q : Fin 2 → K := ![-B g 1, B g 0]
  calc
    _ = ∑ h, (∑ i, p i * A i h) * (∑ j, B h j * q j) := by
      apply Finset.sum_congr rfl
      intro h _
      simp [weight2, detA2, detB2, p, q, Fin.sum_univ_two]
      <;> ring
    _ = ∑ i, p i * (∑ j, (A*B) i j * q j) := sum_linear_atoms A B p q
    _ = _ := by
      simp [p,q,Fin.sum_univ_two]
      <;> ring

theorem sum_weight2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) :
    (∑ g, ∑ h, weight2 A B g h) = (2:K) * (A*B).det := by
  simp_rw [sum_weight2_fixed]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul]
  rw [Matrix.det_fin_two]
  change (A*B) 1 1 * (A*B) 0 0 - (A*B) 1 0 * (A*B) 0 1 -
    (A*B) 0 1 * (A*B) 1 0 + (A*B) 0 0 * (A*B) 1 1 = _
  ring

theorem sum_extWeight2_eq (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (U : Matrix (Fin 2) E K) (V : Matrix E (Fin 2) K)
    (hC : A*B=U*V) (g : J) :
    (∑ h, weight2 A B g h) =
      ∑ e, extWeight2 A B g (fun i => U i e) (fun i => V e i) := by
  let p : Fin 2 → K := ![-A 1 g, A 0 g]
  let q : Fin 2 → K := ![-B g 1, B g 0]
  have hd : (∑ h, weight2 A B g h) =
      ∑ h, (∑ i, p i * A i h) * (∑ j, B h j * q j) := by
    apply Finset.sum_congr rfl
    intro h _
    simp [weight2,detA2,detB2,p,q,Fin.sum_univ_two]
    <;> ring
  have he : (∑ e, extWeight2 A B g (fun i => U i e) (fun i => V e i)) =
      ∑ e, (∑ i, p i * U i e) * (∑ j, V e j * q j) := by
    apply Finset.sum_congr rfl
    intro e _
    simp [extWeight2,p,q,Fin.sum_univ_two]
    <;> ring
  rw [hd,he,sum_linear_atoms A B p q,sum_linear_atoms U V p q,hC]

/-- Adjacent external replacement in a genuine common pair. -/
theorem adjacent_ridge_two [SafeCharFour K]
    (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (U : Matrix (Fin 2) E K) (V : Matrix E (Fin 2) K)
    (hC : A*B=U*V) (hdet : (A*B).det ≠ 0) :
    ∃ g h e, weight2 A B g h ≠ 0 ∧
      extWeight2 A B g (fun i => U i e) (fun i => V e i) ≠ 0 := by
  classical
  have hsum : (∑ g : J, ∑ h : J, weight2 A B g h) ≠ 0 := by
    rw [sum_weight2]
    exact mul_ne_zero SafeCharFour.two_ne hdet
  obtain ⟨g,hg⟩ : ∃ g : J, (∑ h : J, weight2 A B g h) ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hsum (Fintype.sum_eq_zero _ hn)
  obtain ⟨h,hh⟩ : ∃ h : J, weight2 A B g h ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hg (Fintype.sum_eq_zero _ hn)
  have heSum : (∑ e : E, extWeight2 A B g (fun i => U i e) (fun i => V e i)) ≠ 0 := by
    rw [←sum_extWeight2_eq A B U V hC g]
    exact hg
  obtain ⟨e,he⟩ : ∃ e : E, extWeight2 A B g (fun i => U i e) (fun i => V e i) ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact heSum (Fintype.sum_eq_zero _ hn)
  exact ⟨g,h,e,hh,he⟩

end
end SafeSerialFour

#print axioms SafeSerialFour.sum_linear_atoms
#print axioms SafeSerialFour.sum_weight2
#print axioms SafeSerialFour.adjacent_ridge_two
