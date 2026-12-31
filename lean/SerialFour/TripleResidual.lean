import SerialFour.CharThreeScalar
import SerialFour.SafeCharFour
import SerialFour.LocalEndpoint
import SerialFour.TripleEndpoint

open Matrix
namespace SerialFour

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

/-- The local three-by-three chart of any literal paired triple inside a
literal paired full endpoint has no reachable pair under full flag
failure. Both row and donor reordering are realized in the original
rectangular factors. -/
theorem pairedTriple_no_localReach [CharP K 3]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hNo : ¬ SerialFlag A B)
    {i j k l : Fin 4} {g h p q : J}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (h3 : PairedTriple A B i j k g h p) (h4 : PairedFull A B g h p q) :
    ∀ a b d e : Fin 3, ¬ LocalReach3 (A.submatrix ![i,j,k] ![g,h,p])
      (B.submatrix ![g,h,p] ![i,j,k]) a b d e := by
  intro a b d e hr
  obtain ⟨hab,hde⟩ := localReach3_ne hr
  obtain ⟨c,hac,hbc⟩ := exists_third3 a b hab
  obtain ⟨f,hdf,hef⟩ := exists_third3 d e hde
  let rows := emb3 i j k hij hik hjk
  let labs : Fin 3 → J := ![g,h,p]
  let I := rows a
  let J' := rows b
  let K' := rows c
  let G := labs d
  let H := labs e
  let P := labs f
  have hIJ : I≠J' := rows.injective.ne hab
  have hIK : I≠K' := rows.injective.ne hac
  have hJK : J'≠K' := rows.injective.ne hbc
  have hrowl : ∀ a : Fin 3, rows a ≠ l := by
    intro a
    fin_cases a
    · exact hil
    · exact hjl
    · exact hkl
  have hA3 := det_reorder3_ne _ h3.1 hab hac hbc hde hdf hef
  have hB3 := det_reorder3_ne _ h3.2 hde hdf hef hab hac hbc
  have heA : (A.submatrix ![i,j,k] ![g,h,p]).submatrix ![a,b,c] ![d,e,f] =
      A.submatrix ![I,J',K'] ![G,H,P] := by
    ext x y
    fin_cases x <;> fin_cases y <;> rfl
  have heB : (B.submatrix ![g,h,p] ![i,j,k]).submatrix ![d,e,f] ![a,b,c] =
      B.submatrix ![G,H,P] ![I,J',K'] := by
    ext x y
    fin_cases x <;> fin_cases y <;> rfl
  have h3' : PairedTriple A B I J' K' G H P := ⟨heA ▸ hA3,heB ▸ hB3⟩
  have hcast (x : Fin 3) : Fin.castAdd 1 x ≠ (3 : Fin 4) := by
    intro he
    have hh := congrArg Fin.val he
    change x.val = 3 at hh
    omega
  obtain ⟨σ,hσ0,hσ1,hσ2,hσ3⟩ := PairData.exists_perm_four
    (Fin.castAdd 1 d) (Fin.castAdd 1 e) (Fin.castAdd 1 f) 3
    (fun h=>hde (Fin.castAdd_inj.mp h)) (fun h=>hdf (Fin.castAdd_inj.mp h))
    (hcast d) (fun h=>hef (Fin.castAdd_inj.mp h)) (hcast e) (hcast f)
  let labs4 : Fin 4 → J := ![g,h,p,q]
  have hlabs (x : Fin 3) : labs4 (Fin.castAdd 1 x) = labs x := by
    fin_cases x <;> rfl
  have heA4 : (A.submatrix id ![g,h,p,q]).submatrix id σ = A.submatrix id ![G,H,P,q] := by
    ext x y
    fin_cases y
    · change A x (labs4 (σ 0)) = A x G
      rw [hσ0,hlabs]
    · change A x (labs4 (σ 1)) = A x H
      rw [hσ1,hlabs]
    · change A x (labs4 (σ 2)) = A x P
      rw [hσ2,hlabs]
    · change A x (labs4 (σ 3)) = A x q
      rw [hσ3]
      rfl
  have heB4 : (B.submatrix ![g,h,p,q] id).submatrix σ id = B.submatrix ![G,H,P,q] id := by
    ext x y
    fin_cases x
    · change B (labs4 (σ 0)) y = B G y
      rw [hσ0,hlabs]
    · change B (labs4 (σ 1)) y = B H y
      rw [hσ1,hlabs]
    · change B (labs4 (σ 2)) y = B P y
      rw [hσ2,hlabs]
    · change B (labs4 (σ 3)) y = B q y
      rw [hσ3]
      rfl
  have h4' : PairedFull A B G H P q :=
    ⟨heA4 ▸ (col_perm_det_ne_zero _ σ).mpr h4.1,
      heB4 ▸ (row_perm_det_ne_zero _ σ).mpr h4.2⟩
  have hr' : (framePair A B G H).Reach I J' := by
    refine ⟨mul_ne_zero hr.1 hr.2.1,?_⟩
    rcases hr.2.2 with h|h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact hNo (serialFlag_of_reached_chain4 hIJ hIK (hrowl a) hJK
    (hrowl b) (hrowl c) hr' h3' h4')

/-- The minors in the two-dimensional residual chart after the first
local pivot, with scalar pivot factors retained. -/
def residualTripleA (A : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  fun i d => minorA3 A 0 i.succ 0 d.succ
def residualTripleB (B : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  fun d i => minorB3 B 0 i.succ 0 d.succ

/-- In a nonsingular local triple with no reachable pair, a nonzero
first pivot leaves exactly the two opposite pure residual orientations. -/
theorem residualTriple_opposite (A B : Matrix (Fin 3) (Fin 3) K)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h0 : A 0 0 * B 0 0 ≠ 0)
    (hNo : ∀ i j d e, ¬ LocalReach3 A B i j d e) :
    (Off01 (residualTripleA A) (residualTripleB B) 0 ∧
      Off10 (residualTripleA A) (residualTripleB B) 1) ∨
    (Off10 (residualTripleA A) (residualTripleB B) 0 ∧
      Off01 (residualTripleA A) (residualTripleB B) 1) := by
  let ar := residualTripleA A
  let br := residualTripleB B
  have hAr : ar.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change minorA3 A 0 1 0 1 * minorA3 A 0 2 0 2 -
      minorA3 A 0 1 0 2 * minorA3 A 0 2 0 1 ≠ 0
    rw [det_minorA3]
    have he : A.submatrix (![0,1,2] : Fin 3 → Fin 3) ![0,1,2] = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [he]
    exact mul_ne_zero (mul_ne_zero_iff.mp h0).1 hA
  have hBr : br.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change minorB3 B 0 1 0 1 * minorB3 B 0 2 0 2 -
      minorB3 B 0 2 0 1 * minorB3 B 0 1 0 2 ≠ 0
    rw [mul_comm (minorB3 B 0 2 0 1),det_minorB3]
    have he : B.submatrix (![0,1,2] : Fin 3 → Fin 3) ![0,1,2] = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [he]
    exact mul_ne_zero (mul_ne_zero_iff.mp h0).2 hB
  have hNo2 : ¬ Serial2 ar br := by
    rintro ⟨d,e,_,i,ha,hb⟩
    exact hNo 0 i.succ 0 d.succ ⟨ha,hb,Or.inl h0⟩
  have hc : Compatible2 ar br 0 1 :=
    ⟨by simpa [Matrix.det_fin_two,detA2] using hAr,by simpa [Matrix.det_fin_two,detB2] using hBr⟩
  obtain ⟨d,e,hd,he⟩ := offdiag_pair_of_noSerial2 hNo2 hc
  fin_cases d <;> fin_cases e
  · exact False.elim (hd.1 he.1)
  · exact Or.inl ⟨hd,he⟩
  · exact Or.inr ⟨he,hd⟩
  · exact False.elim (hd.1 he.1)

#print axioms pairedTriple_no_localReach
#print axioms residualTriple_opposite

end SerialFour
