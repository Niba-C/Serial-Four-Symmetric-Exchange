import ExactExchange.LiftActual

open scoped BigOperators Matrix

namespace MatroidGap

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J]

noncomputable section

/-- Replace the specified distinct literal standard-coordinate basis columns by
columns of T, indexed by the specified distinct donor labels. -/
def replaceColumns {W : Type*} [Fintype W] (T : Matrix J J K)
    (t d : W ↪ J) : Matrix J J K :=
  Matrix.of fun i j => if h : ∃ w, t w = j then T i (d (Classical.choose h))
    else if i = j then 1 else 0

@[simp] theorem replaceColumns_selected {W : Type*} [Fintype W]
    (T : Matrix J J K) (t d : W ↪ J) (i : J) (w : W) :
    replaceColumns T t d i (t w) = T i (d w) := by
  classical
  let h : ∃ u, t u = t w := ⟨w,rfl⟩
  have he : Classical.choose h = w := t.injective (Classical.choose_spec h)
  simp only [replaceColumns,Matrix.of_apply,dif_pos h,he]

/-- The determinant of the literal whole basis-replacement matrix equals
the actual exchange minor (simultaneous row/column reindexing). -/
theorem replaceColumns_det {W : Type*} [Fintype W] [DecidableEq W]
    (T : Matrix J J K) (t d : W ↪ J) :
    (replaceColumns T t d).det = (T.submatrix t d).det := by
  classical
  let M := replaceColumns T t d
  let s := Finset.univ.map t
  have hm : Matrix.of (s.piecewise M.transpose.row (Matrix.row (1 : Matrix J J K))) =
      M.transpose := by
    ext i j
    by_cases hi : i ∈ s
    · simp [hi]
    · have hn : ¬ ∃ w, t w = i := by
        rintro ⟨w,hw⟩
        exact hi (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
      have hn' : ¬ ∃ w, i = t w := by
        rintro ⟨w,hw⟩
        exact hn ⟨w,hw.symm⟩
      simp [hi,M,replaceColumns,hn,hn',Matrix.one_apply,eq_comm]
  have hdet := Matrix.det_piecewise_one_eq_submatrix_det M.transpose s
  rw [hm] at hdet
  have ht : M.det =
      (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det := by
    change M.transpose.det =
      ((M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).transpose).det at hdet
    simpa only [Matrix.det_transpose] using hdet
  let u : W → ↥s := fun w => ⟨t w,Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩
  have hu : Function.Bijective u := by
    constructor
    · intro x y h
      exact t.injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨w,_,hw⟩ := Finset.mem_map.mp x.property
      exact ⟨w,Subtype.ext hw⟩
  let e := Equiv.ofBijective u hu
  have he : (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).submatrix e e =
      T.submatrix t d := by
    ext i j
    change M (t i) (t j) = T (t i) (d j)
    exact replaceColumns_selected T t d (t i) j
  calc
    M.det = (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det := ht
    _ = ((M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (T.submatrix t d).det := congrArg Matrix.det he

variable {F G : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

def transitionA (T : Matrix (F ⊕ G) (F ⊕ G) K) (X : Finset (F ⊕ G)) :
    Matrix ↥X (F ⊕ G) K := T.submatrix Subtype.val id

def transitionB (T : Matrix (F ⊕ G) (F ⊕ G) K) (X : Finset (F ⊕ G)) :
    Matrix (F ⊕ G) ↥X K := T⁻¹.submatrix id Subtype.val

theorem transition_identity (T : Matrix (F ⊕ G) (F ⊕ G) K)
    (hT : T.det ≠ 0) (X : Finset (F ⊕ G)) :
    transitionA T X * transitionB T X = 1 := by
  have h := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  ext x y
  have he := congrArg (fun M : Matrix (F ⊕ G) (F ⊕ G) K => M x.val y.val) h
  change (T * T⁻¹) x.val y.val = (1 : Matrix (F ⊕ G) (F ⊕ G) K) x.val y.val at he
  simpa [transitionA,transitionB,Matrix.mul_apply,Matrix.one_apply] using he

def targetInAmbient (X : Finset (F ⊕ G)) {W : Type*} (t : W ↪ ↥X) :
    W ↪ (F ⊕ G) :=
  ⟨fun w => (t w).val, fun _ _ h => t.injective (Subtype.ext h)⟩

/-- Literal simultaneous exchange of two bases: P is the standard basis and
D consists of the columns of invertible T.  The first determinant checks
P after replacement. The second checks D after replacement in the original
ambient coordinates, not only in donor coordinates. -/
def ActualAttained (T : Matrix (F ⊕ G) (F ⊕ G) K) (X : Finset (F ⊕ G))
    (q : ℕ) : Prop :=
  ∃ (Fs : Finset F) (Gs : Finset G) (t : (↥Fs ⊕ ↥Gs) ↪ ↥X),
    Gs.card = q ∧
    (replaceColumns T (targetInAmbient X t) (donorEmbedding Fs Gs)).det ≠ 0 ∧
    (T * replaceColumns T⁻¹ (donorEmbedding Fs Gs) (targetInAmbient X t)).det ≠ 0

theorem actualAttained_iff (T : Matrix (F ⊕ G) (F ⊕ G) K)
    (hT : T.det ≠ 0) (X : Finset (F ⊕ G)) (q : ℕ) :
    ActualAttained T X q ↔ Attained (transitionA T X) (transitionB T X) q := by
  classical
  constructor
  · rintro ⟨Fs,Gs,t,hq,ha,hb⟩
    rw [replaceColumns_det] at ha
    rw [Matrix.det_mul,replaceColumns_det] at hb
    exact ⟨Fs,Gs,t,hq,ha,fun hz => hb (by rw [show
      (T⁻¹.submatrix (donorEmbedding Fs Gs) (targetInAmbient X t)).det = 0 from hz,
      mul_zero])⟩
  · rintro ⟨Fs,Gs,t,hq,ha,hb⟩
    refine ⟨Fs,Gs,t,hq,?_ ,?_⟩
    · rw [replaceColumns_det]
      exact ha
    · rw [Matrix.det_mul,replaceColumns_det]
      exact mul_ne_zero hT hb

/-- Downward gap for literal simultaneous replacements of actual bases. -/
theorem actual_downward_gap (T : Matrix (F ⊕ G) (F ⊕ G) K)
    (hT : T.det ≠ 0) (X : Finset (F ⊕ G)) (q : ℕ) (hq : 0 < q)
    (ha : ActualAttained T X q) (hno : ¬ ActualAttained T X (q-1)) :
    2*q ≤ Fintype.card G := by
  apply downward_gap (transitionA T X) (transitionB T X) (transition_identity T hT X) q hq
  · exact (actualAttained_iff T hT X q).1 ha
  · intro hb
    exact hno ((actualAttained_iff T hT X (q-1)).2 hb)

#print axioms replaceColumns_det
#print axioms actualAttained_iff
#print axioms actual_downward_gap

end
end MatroidGap
