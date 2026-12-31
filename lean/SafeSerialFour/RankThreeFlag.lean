import SafeSerialFour.SafeCharFour
import SafeSerialFour.RankThree

namespace SafeSerialFour
noncomputable section

variable {K J : Type*} [Field K]

def emb2 {V : Type*} (x y : V) (hxy : x ≠ y) : Fin 2 ↪ V :=
  ⟨![x,y], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]⟩

def emb3 {V : Type*} (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fin 3 ↪ V :=
  ⟨![x,y,z], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]⟩

def other2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem other2_ne (i : Fin 2) : i ≠ other2 i := by
  fin_cases i <;> decide

theorem detA2_reordered {A : Matrix (Fin 2) J K} {g h : J}
    (hc : detA2 A g h ≠ 0) (i : Fin 2) :
    A i g * A (other2 i) h - A i h * A (other2 i) g ≠ 0 := by
  fin_cases i
  · exact hc
  · change A 1 g * A 0 h - A 1 h * A 0 g ≠ 0
    have he : A 1 g * A 0 h - A 1 h * A 0 g = -detA2 A g h := by
      unfold detA2
      ring
    rw [he]
    exact neg_ne_zero.mpr hc

theorem detB2_reordered {B : Matrix J (Fin 2) K} {g h : J}
    (hc : detB2 B g h ≠ 0) (i : Fin 2) :
    B g i * B h (other2 i) - B g (other2 i) * B h i ≠ 0 := by
  fin_cases i
  · exact hc
  · change B g 1 * B h 0 - B g 0 * B h 1 ≠ 0
    have he : B g 1 * B h 0 - B g 0 * B h 1 = -detB2 B g h := by
      unfold detB2
      ring
    rw [he]
    exact neg_ne_zero.mpr hc

theorem serialFlag_two_of_serial2 (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K)
    (hs : Serial2 A B) : SerialFlag A B := by
  obtain ⟨g,h,hc,i,ha,hb⟩ := hs
  let rr := emb2 i (other2 i) (other2_ne i)
  let r : Equiv.Perm (Fin 2) := Equiv.ofBijective rr
    ⟨rr.injective, Finite.injective_iff_surjective.mp rr.injective⟩
  let d : Fin 2 ↪ J := emb2 g h (compatible2_ne hc)
  refine ⟨r,d,?_⟩
  intro k hk
  have hks : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hks with rfl | rfl | rfl
  · simp [Matrix.det_fin_zero]
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    change A i g ≠ 0 ∧ B g i ≠ 0
    exact ⟨ha,hb⟩
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    change (A i g * A (other2 i) h - A i h * A (other2 i) g ≠ 0) ∧
      (B g i * B h (other2 i) - B g (other2 i) * B h i ≠ 0)
    exact ⟨detA2_reordered hc.1 i, detB2_reordered hc.2 i⟩

theorem serialFlag_three_of_pivot (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K)
    (hs : HasSerialPivot3 A B) : SerialFlag A B := by
  obtain ⟨i,g,ha,hb,hser⟩ := hs
  obtain ⟨h,l,hc,j,haj,hbj⟩ := hser
  have hhl : h ≠ l := compatible2_ne hc
  have hgh : g ≠ h := by
    intro he
    subst h
    exact haj (pivotA_self A i g ha j)
  have hgl : g ≠ l := by
    intro he
    subst l
    apply hc.1
    simp [detA2, pivotA_self A i g ha]
  let s := i.succAbove j
  let t := i.succAbove (other2 j)
  have his : i ≠ s := Ne.symm (i.succAbove_ne j)
  have hit : i ≠ t := Ne.symm (i.succAbove_ne (other2 j))
  have hst : s ≠ t := fun he => other2_ne j (Fin.succAbove_right_injective he)
  let rr := emb3 i s t his hit hst
  let r : Equiv.Perm (Fin 3) := Equiv.ofBijective rr
    ⟨rr.injective, Finite.injective_iff_surjective.mp rr.injective⟩
  let d : Fin 3 ↪ J := emb3 g h l hgh hgl hhl
  have hAres := detA2_reordered hc.1 j
  have hBres := detB2_reordered hc.2 j
  refine ⟨r,d,?_⟩
  intro k hk
  have hks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hks with rfl | rfl | rfl | rfl
  · simp [Matrix.det_fin_zero]
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    change A i g ≠ 0 ∧ B g i ≠ 0
    exact ⟨ha,hb⟩
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    change (A i g * A s h - A i h * A s g ≠ 0) ∧
      (B g i * B h s - B g s * B h i ≠ 0)
    have hA : A i g * A s h - A i h * A s g = A i g * pivotA A i g j h := by
      dsimp [s,pivotA]
      field_simp [ha]
      <;> ring
    have hB : B g i * B h s - B g s * B h i = B g i * pivotB B i g h j := by
      dsimp [s,pivotB]
      field_simp [hb]
      <;> ring
    exact ⟨hA.symm ▸ mul_ne_zero ha haj,hB.symm ▸ mul_ne_zero hb hbj⟩
  · rw [Matrix.det_fin_three, Matrix.det_fin_three]
    change (A i g * A s h * A t l - A i g * A s l * A t h -
      A i h * A s g * A t l + A i h * A s l * A t g +
      A i l * A s g * A t h - A i l * A s h * A t g ≠ 0) ∧
      (B g i * B h s * B l t - B g i * B h t * B l s -
      B g s * B h i * B l t + B g s * B h t * B l i +
      B g t * B h i * B l s - B g t * B h s * B l i ≠ 0)
    have hA : A i g * A s h * A t l - A i g * A s l * A t h -
      A i h * A s g * A t l + A i h * A s l * A t g +
      A i l * A s g * A t h - A i l * A s h * A t g =
      A i g * (pivotA A i g j h * pivotA A i g (other2 j) l -
        pivotA A i g j l * pivotA A i g (other2 j) h) := by
      dsimp [s,t,pivotA]
      field_simp [ha]
      <;> ring
    have hB : B g i * B h s * B l t - B g i * B h t * B l s -
      B g s * B h i * B l t + B g s * B h t * B l i +
      B g t * B h i * B l s - B g t * B h s * B l i =
      B g i * (pivotB B i g h j * pivotB B i g l (other2 j) -
        pivotB B i g h (other2 j) * pivotB B i g l j) := by
      dsimp [s,t,pivotB]
      field_simp [hb]
      <;> ring
    exact ⟨hA.symm ▸ mul_ne_zero ha hAres,hB.symm ▸ mul_ne_zero hb hBres⟩

theorem rectangular_serial_three [SafeCharFour K] [Fintype J]
    (A : Matrix (Fin 3) J K) (B : Matrix J (Fin 3) K) (hAB : A*B=1) :
    SerialFlag A B :=
  serialFlag_three_of_pivot A B (exists_serial_pivot3 A B hAB)

theorem rectangular_serial_two [Fintype J]
    (A : Matrix (Fin 2) J K) (B : Matrix J (Fin 2) K) (hAB : A*B=1) :
    SerialFlag A B := by
  apply serialFlag_two_of_serial2
  apply serial2_of_det_mul_diag
  · simp [hAB]
  · simp [hAB]
  · simp [hAB]

end
end SafeSerialFour

#print axioms SafeSerialFour.serialFlag_three_of_pivot
#print axioms SafeSerialFour.rectangular_serial_three
#print axioms SafeSerialFour.rectangular_serial_two
