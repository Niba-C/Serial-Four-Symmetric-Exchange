import SafeSerialFour.SafeCharFour
import SafeSerialFour.PairEndpointDet

open Matrix
open scoped BigOperators
namespace SafeSerialFour
noncomputable section
variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

def PairedTriple (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (i j k : Fin 4) (g h x : J) : Prop :=
  (A.submatrix ![i,j,k] ![g,h,x]).det ≠ 0 ∧ (B.submatrix ![g,h,x] ![i,j,k]).det ≠ 0

def PairedFull (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K)
    (g h x y : J) : Prop :=
  (A.submatrix id ![g,h,x,y]).det ≠ 0 ∧ (B.submatrix ![g,h,x,y] id).det ≠ 0

theorem fourCols_submatrix (A : Matrix (Fin 4) J K) (g h x y : J) :
    fourCols (fun i => A i g) (fun i => A i h) (fun i => A i x) (fun i => A i y) =
    A.submatrix id ![g,h,x,y] := by
  ext i j
  fin_cases j <;> rfl

theorem fourRows_submatrix (B : Matrix J (Fin 4) K) (g h x y : J) :
    (fourCols (fun i => B g i) (fun i => B h i) (fun i => B x i) (fun i => B y i)).transpose =
    B.submatrix ![g,h,x,y] id := by
  ext i j
  fin_cases i <;> rfl

theorem paired_full_of_fourCols {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h x y : J}
    (ha : (fourCols (fun i => A i g) (fun i => A i h) (fun i => A i x) (fun i => A i y)).det ≠ 0)
    (hb : (fourCols (fun i => B g i) (fun i => B h i) (fun i => B x i) (fun i => B y i)).det ≠ 0) :
    PairedFull A B g h x y := by
  rw [fourCols_submatrix] at ha
  rw [←Matrix.det_transpose, fourRows_submatrix] at hb
  exact ⟨ha,hb⟩

theorem paired_triple_of_ext [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k l : Fin 4} {g h x : J}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (ha : (fourCols (fun i => A i g) (fun i => A i h) (fun i => A i x) (basisVec l)).det ≠ 0)
    (hb : (fourCols (fun i => B g i) (fun i => B h i) (fun i => B x i) (basisVec l)).det ≠ 0) :
    PairedTriple A B i j k g h x := by
  have ha' := (fourCols_external_three_ne_zero _ _ _ hij hik hil hjk hjl hkl).mp ha
  have hb' := (fourCols_external_three_ne_zero _ _ _ hij hik hil hjk hjl hkl).mp hb
  have heA : Matrix.of (fun (r c : Fin 3) => (![fun i=>A i g,fun i=>A i h,fun i=>A i x] :
      Fin 3 → Fin 4 → K) c (![i,j,k] r)) = A.submatrix ![i,j,k] ![g,h,x] := by
    ext r c
    fin_cases c <;> rfl
  have heB : (Matrix.of (fun (r c : Fin 3) => (![fun i=>B g i,fun i=>B h i,fun i=>B x i] :
      Fin 3 → Fin 4 → K) c (![i,j,k] r))).transpose = B.submatrix ![g,h,x] ![i,j,k] := by
    ext r c
    fin_cases r <;> rfl
  rw [heA] at ha'
  rw [←Matrix.det_transpose,heB] at hb'
  exact ⟨ha',hb'⟩

theorem col_perm_det_ne_zero [SafeCharFour K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (e : Equiv.Perm (Fin n)) :
    (M.submatrix id e).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [Matrix.det_permute']
  have hs : (↑(↑(Equiv.Perm.sign e):ℤ):K) ≠ 0 := intUnit_cast_ne_zero (K:=K) (Equiv.Perm.sign e)
  exact ⟨fun h hM => h (by rw [hM,mul_zero]),mul_ne_zero hs⟩

theorem pairedTriple_row_swap [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k : Fin 4} {g h x : J} (hp : PairedTriple A B i j k g h x) :
    PairedTriple A B j i k g h x := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have ha : (A.submatrix ![i,j,k] ![g,h,x]).submatrix e id = A.submatrix ![j,i,k] ![g,h,x] := by
    ext r c
    fin_cases r <;> rfl
  have hb : (B.submatrix ![g,h,x] ![i,j,k]).submatrix id e = B.submatrix ![g,h,x] ![j,i,k] := by
    ext r c
    fin_cases c <;> rfl
  exact ⟨ha ▸ (row_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (col_perm_det_ne_zero _ e).mpr hp.2⟩

theorem pairedTriple_label_swap [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k : Fin 4} {g h x : J} (hp : PairedTriple A B i j k g h x) :
    PairedTriple A B i j k h g x := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have ha : (A.submatrix ![i,j,k] ![g,h,x]).submatrix id e = A.submatrix ![i,j,k] ![h,g,x] := by
    ext r c
    fin_cases c <;> rfl
  have hb : (B.submatrix ![g,h,x] ![i,j,k]).submatrix e id = B.submatrix ![h,g,x] ![i,j,k] := by
    ext r c
    fin_cases r <;> rfl
  exact ⟨ha ▸ (col_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (row_perm_det_ne_zero _ e).mpr hp.2⟩

theorem pairedFull_label_swap [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {g h x y : J} (hp : PairedFull A B g h x y) : PairedFull A B h g x y := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have ha : (A.submatrix id ![g,h,x,y]).submatrix id e = A.submatrix id ![h,g,x,y] := by
    ext r c
    fin_cases c <;> rfl
  have hb : (B.submatrix ![g,h,x,y] id).submatrix e id = B.submatrix ![h,g,x,y] id := by
    ext r c
    fin_cases r <;> rfl
  exact ⟨ha ▸ (col_perm_det_ne_zero _ e).mpr hp.1,hb ▸ (row_perm_det_ne_zero _ e).mpr hp.2⟩

theorem framePair_swap (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (g h : J) :
    framePair A B h g = (framePair A B g h).swapLabels := rfl

/-- An actual reached row pair, paired triple, and full endpoint, with a
specified nonzero first pivot, give every literal prefix determinant. -/
theorem serialFlag_of_chain4 [SafeCharFour K] {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k l : Fin 4} {g h x y : J}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (h1 : A i g * B g i ≠ 0) (h2 : (framePair A B g h).pairWeight i j ≠ 0)
    (h3 : PairedTriple A B i j k g h x) (h4 : PairedFull A B g h x y) :
    SerialFlag A B := by
  obtain ⟨r,hr0,hr1,hr2,hr3⟩ := PairData.exists_perm_four i j k l hij hik hil hjk hjl hkl
  let f : Fin 4 → J := ![g,h,x,y]
  have hf : Function.Injective f := by
    intro a b he
    by_contra hn
    exact h4.1 (Matrix.det_zero_of_column_eq (M:=A.submatrix id f) hn (fun k=>by
      change A k (f a) = A k (f b)
      rw [he]))
  let d : Fin 4 ↪ J := ⟨f,hf⟩
  refine ⟨r,d,?_⟩
  intro n hn
  have hc : n=0∨n=1∨n=2∨n=3∨n=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · simp [Matrix.det_fin_zero]
  · rw [Matrix.det_fin_one,Matrix.det_fin_one]
    change A (r 0) g ≠ 0 ∧ B g (r 0) ≠ 0
    rw [hr0]
    exact mul_ne_zero_iff.mp h1
  · rw [Matrix.det_fin_two,Matrix.det_fin_two]
    change A (r 0) g * A (r 1) h - A (r 0) h * A (r 1) g ≠ 0 ∧
      B g (r 0) * B h (r 1) - B g (r 1) * B h (r 0) ≠ 0
    rw [hr0,hr1]
    exact mul_ne_zero_iff.mp h2
  · have heA : A.submatrix (takeEmbedding r.toEmbedding 3 hn) (takeEmbedding d 3 hn) =
        A.submatrix ![i,j,k] ![g,h,x] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [takeEmbedding,d,f,hr0,hr1,hr2]
    have heB : B.submatrix (takeEmbedding d 3 hn) (takeEmbedding r.toEmbedding 3 hn) =
        B.submatrix ![g,h,x] ![i,j,k] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [takeEmbedding,d,f,hr0,hr1,hr2]
    rw [heA,heB]
    exact h3
  · have heA : A.submatrix (takeEmbedding r.toEmbedding 4 hn) (takeEmbedding d 4 hn) =
        (A.submatrix id f).submatrix r id := rfl
    have heB : B.submatrix (takeEmbedding d 4 hn) (takeEmbedding r.toEmbedding 4 hn) =
        (B.submatrix f id).submatrix id r := rfl
    rw [heA,heB]
    exact ⟨(row_perm_det_ne_zero _ r).mpr h4.1,(col_perm_det_ne_zero _ r).mpr h4.2⟩

theorem serialFlag_of_reached_chain4 [SafeCharFour K]
    {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K}
    {i j k l : Fin 4} {g h x y : J}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hr : (framePair A B g h).Reach i j)
    (h3 : PairedTriple A B i j k g h x) (h4 : PairedFull A B g h x y) :
    SerialFlag A B := by
  rcases hr.2 with hact | hact
  · rcases hact with ha | hb
    · exact serialFlag_of_chain4 hij hik hil hjk hjl hkl ha hr.1 h3 h4
    · apply serialFlag_of_chain4 hij hik hil hjk hjl hkl (g:=h) (h:=g) (x:=x) (y:=y) hb
      · simpa [framePair_swap A B g h] using hr.1
      · exact pairedTriple_label_swap h3
      · exact pairedFull_label_swap h4
  · rcases hact with ha | hb
    · exact serialFlag_of_chain4 (Ne.symm hij) hjk hjl hik hil hkl ha
        (by simpa [←PairData.pairWeight_symm (framePair A B g h) i j] using hr.1)
        (pairedTriple_row_swap h3) h4
    · apply serialFlag_of_chain4 (Ne.symm hij) hjk hjl hik hil hkl
        (g:=h) (h:=g) (x:=x) (y:=y) hb
      · simpa [framePair_swap A B g h,←PairData.pairWeight_symm (framePair A B g h) i j] using hr.1
      · exact pairedTriple_label_swap (pairedTriple_row_swap h3)
      · exact pairedFull_label_swap h4

namespace PairEndpoint
variable {A : Matrix (Fin 4) J K} {B : Matrix J (Fin 4) K} {g h : J}
variable (E : PairEndpoint A B g h)

/-- Every external coordinate outside a reached pair is forbidden, because
otherwise the two subsequent stages would complete a literal serial flag. -/
theorem reached_external_forbidden [SafeCharFour K] (hNo : ¬SerialFlag A B)
    {i j l : Fin 4} (hr : (framePair A B g h).Reach i j) (hli : l≠i) (hlj : l≠j) :
    Forbidden E.Ar E.Br E.U E.V l := by
  have hij := PairData.reach_ne hr
  obtain ⟨k,hik,hjk,hlk⟩ := PairData.exists_fourth i j l hij (Ne.symm hli) (Ne.symm hlj)
  intro x y hc
  by_contra hExt
  obtain ⟨ha,hb⟩ := E.compatible_full hc
  obtain ⟨ha',hb'⟩ := E.compatible_ext hExt
  have h4 := paired_full_of_fourCols ha hb
  have h3 := paired_triple_of_ext hij hik (Ne.symm hli) hjk (Ne.symm hlj)
    (Ne.symm hlk) ha' hb'
  exact hNo (serialFlag_of_reached_chain4 hij hik (Ne.symm hli) hjk (Ne.symm hlj)
    (Ne.symm hlk) hr h3 h4)

end PairEndpoint

/-- Senior two-donor obstruction for literal finite rectangular matrices:
in a failed four-prefix frame, both active labels have zero Gram pair minor. -/
theorem senior_pair_zero_of_noFlag [SafeCharFour K]
    (A : Matrix (Fin 4) J K) (B : Matrix J (Fin 4) K) (hAB : A*B=1)
    (hNo : ¬SerialFlag A B) {g h : J} (hg : IsActive A B g) (hh : IsActive A B h) :
    pairTerm (B*A) g h = 0 := by
  by_contra hT
  obtain ⟨E⟩ := pairEndpoint_exists A B hAB hT
  have hBoth : (framePair A B g h).BothActive := by
    obtain ⟨i,ha,hb⟩ := hg
    obtain ⟨j,hc,hd⟩ := hh
    exact ⟨⟨i,mul_ne_zero ha hb⟩,⟨j,mul_ne_zero hc hd⟩⟩
  have hz := PairData.gram_zero_of_projected_both E.Ar E.Br E.normalized
    (E.atom_sum hAB) (E.UV_det_ne_zero hT) E.kernel E.complementary_tests
    (fun i j k hr hik hjk => E.reached_external_forbidden hNo hr hik hjk) hBoth
  exact hT ((framePair_gram A B g h).symm ▸ hz)

end
end SafeSerialFour

#print axioms SafeSerialFour.serialFlag_of_reached_chain4
#print axioms SafeSerialFour.PairEndpoint.reached_external_forbidden
#print axioms SafeSerialFour.senior_pair_zero_of_noFlag
